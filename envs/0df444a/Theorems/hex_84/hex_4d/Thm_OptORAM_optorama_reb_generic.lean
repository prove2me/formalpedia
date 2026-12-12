-- Prove2me | Theorems.hex_84.hex_4d.Thm_OptORAM_optorama_reb_generic
-- name    : OptORAM.optorama_reb_generic
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-12T18:24:51.293695+00:00
-- url     : https://prove2.me/theorems/844d8472-9372-5959-af31-a183ed7e0f83
-- title:
--   OptORAMa: generic rebuild-access step relation
-- statement:
--   A generic (not instance-specific) statement of the rebuild step. Fix access parameters `a : APar w`, rebuild parameters `p : RPar w`, a rebuild-circuit record `R`, hybrid-world data (`Pb`, `b`, table sizes `n`, table machines `M`, fuels `fu`, simulators `Sim`, stash kernels `κ`, merge tape types/laws/maps `mU mν mG`), fuels `fP fB fE fC`, the layout facts `hlay hdis HLy`, and an access index `c` with `a.due (c+1) = true` (the access is followed by a rebuild). Assume the listed instance hypotheses: the access and rebuild hypotheses `AHyp`/`RHyp`, `HypA`, `HypCR`, `HypB`, `HypD`, the per-level relation `LevR`, table/machine/fuel agreement between world and controller (`hM`, `hfu`, `hMe`, `hfue`, `hMB`, `hfuB`), injectivity of the level-to-table map `bt`, cost bounds (`hcostE`, `hcB`), address/footprint facts for the rebuild circuits `cA`/`cB` (`hfX`, `hfS`, `hD2`, `hImg`), the extract-loop guard `hgk`, the source-list facts `hnA htrA hsrc`, and the merge coupling `hMrg : MrgHyp …`. Then the step relation `StepRel` holds at `c` for the world `WPW …` and the plain-data controller `νAccM a p O fB fE fC` / `progAccM a p O fB fE fC` with the relation `RelA`.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892, https://eprint.iacr.org/2018/892; intermediate object of the Lean proof of OptORAM.optorama_hard (Theorem 9.2)

import Mathlib
import Definitions.hex_76.hex_60.Def_OblivRAM
import Definitions.hex_e5.hex_1f.Def_OptORAMMachine
import Definitions.hex_da.hex_49.Def_OptORAMWorld
import Definitions.hex_50.hex_85.Def_OptORAMBridge
import Definitions.hex_7c.hex_f2.Def_OptORAMReb

-- Rationale: generic rebuild step used by optorama_step_reb; the rebuild proof (~1.3 MB) is split into this, optorama_reb_merge and the instance file.

set_option autoImplicit false

namespace OptORAM

open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict
  Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall
  Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall Headline.PRun
  Headline.WIdeal Headline.WRel Headline.Access Headline.Rebuild Headline.WRelF Headline.WOram Headline.WSched
  Headline.HSched Headline.DView Headline.Contr Headline.WMark Headline.WDoom Headline.WSeg Headline.WSim
  Headline.WRelR3 Headline.WRelGM Headline.WRelR5 Headline.WRelR6 Headline.WRelR7 Headline.WRelR8
  Headline.WRelR4 Headline.WRelR12 Headline.PData
open Classical
open Headline

variable {w : ℕ}
variable {m₁ m₂ : ℕ} (a : APar w) (p : RPar w) (R : RCon (withR a p) p m₁ m₂) (Pb : WOL.Pub w) (b : BP)
  (O : Oracle w) {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w)
  (fP : ℕ) (fB fE fC : ℕ → ℕ)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))

/-- **The rebuild step, generic form (piece of `OptORAM.optorama_hard`).** For any access/rebuild
parameters `a p R`, hybrid-world data `Pb b n M fu Tl Sim κ mU mν mG` and fuels, at an access `c`
followed by a rebuild: if the access/rebuild hypotheses (`AHyp`, `RHyp`, `HypA`, `HypCR`, `HypB`,
`HypD`, `LevR`, the layout, cost, source and footprint facts listed) and the merge coupling `MrgHyp`
hold, then the step relation `StepRel` of the world `WPW …` and the data controller
`νAccM`/`progAccM` carries `RelA` from `c` to `c + 1`. -/
theorem optorama_reb_generic (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
    (HLy : ∀ c, a.due c = true → RLay a p c) (c : ℕ) (hAR : AHyp a c ∧ (a.due (c + 1) = true → RHyp a p (c + 1)))
    (hd : a.due (c + 1) = true) (hcT : c < b.T) (hKL : b.KL = a.L) (hP0 : 0 < b.P0) (hKpos : 0 < b.KL)
    (hdW : due b.P0 (c + 1) = true)
    (nbB : ℕ) (HA : HypA (withR a p) Pb b (NL := NL) c nbB) (HC : HypCR (withR a p) Pb b c)
    (hL8 : 8 * a.L ≤ 2 ^ w)
    (xe : ℕ → Bool) (hxe : ∀ j, xe j = p.xl (c + 1) j)
    (HLv : ∀ j < a.L, LevR (m₁ := m₁) (m₂ := m₂) (withR a p) Pb b n M fu c j xe)
    (hfR : ∀ j < a.L, a.full c j = true → fullR b.KL (c / b.P0) j = true)
    (hM : ∀ j < a.L, a.full c j = true → M (bt b.KL (c / b.P0) j) = a.Mc c j)
    (hfu : ∀ j < a.L, a.full c j = true → fu (bt b.KL (c / b.P0) j) = fC j)
    (hxf : ∀ j < (withR a p).L, p.xl (c + 1) j = true → (withR a p).full c j = true)
    (hMe : ∀ j < (withR a p).L, p.xl (c + 1) j = true →
      M (bt b.KL (c / b.P0) j) = (cExt (withR a p) p (c + 1) j).M)
    (hfue : ∀ j < (withR a p).L, p.xl (c + 1) j = true → fu (bt b.KL (c / b.P0) j) = fE j)
    (hbt : ∀ j j', j < (withR a p).L → j' < (withR a p).L → (withR a p).full c j = true →
      (withR a p).full c j' = true → bt b.KL (c / b.P0) j = bt b.KL (c / b.P0) j' → j = j')
    (hcostE : ∀ j < (withR a p).L, (withR a p).full c j = true → xe j = true →
      ∃ (Cb Cl Ce : ℝ) (Sp : ℕ), OblivHT2.HTCostX (n (bt b.KL (c / b.P0) j)) m₁ m₂ (M (bt b.KL (c / b.P0) j))
        (fu (bt b.KL (c / b.P0) j)) Cb Cl Ce Sp ∧ Ce ≤ (p.cCE j : ℝ) ∧ Sp ≤ (withR a p).cSp j)
    (hAx : ∀ l < p.nX, p.xa0 + 0 + l < (withR a p).NP)
    (hgk : gokT (withR a p).SpP (p.CX (c + 1)) (sumLen b.L (b.ipF c + Dict.cnt ((withR a p).pL c) +
        Dict.cnt ((withR a p).pI c)))
      ((List.range p.nX).map fun l => b.L.getD (b.ipF c + Dict.cnt ((withR a p).pL c) +
        Dict.cnt ((withR a p).pI c) + l) []) = true)
    (hnA : Pb.nA c = p.nX) (htrA : Pb.trA c = WRelQ.trAg (withR a p) p c)
    (hsrc : Pb.srcs c = (WRelQ.xlv (withR a p) p (c + 1)).map fun j => bt b.KL (c / b.P0) j)
    (hfX : ∀ j < (withR a p).L, p.xl (c + 1) j = true → ∀ y, (withR a p).csb j ≤ y →
      y < (withR a p).cbase j + (withR a p).cSp j →
      (y < p.xout ∨ p.xout + p.nX ≤ y) ∧ (y < (withR a p).sbP ∨ (withR a p).sbP + 990 ≤ y) ∧
      ∀ (t : OblivCircuit.Circuit.Tape (p.cA (c + 1))) (m : Mem w), OblivCircuit.Circuit.run (p.cA (c + 1)) t m y = m y)
    (hfS : ∀ j < (withR a p).L, (withR a p).full c j = true → p.xl (c + 1) j = false → j ≠ p.tj (c + 1) →
      ∀ y, (withR a p).csb j ≤ y → y < (withR a p).cbase j + (withR a p).cSp j →
      (y < p.xout ∨ p.xout + p.nX ≤ y) ∧ (y < (withR a p).sbP ∨ (withR a p).sbP + 990 ≤ y) ∧
      (∀ (t : OblivCircuit.Circuit.Tape (p.cA (c + 1))) (m : Mem w),
        OblivCircuit.Circuit.run (p.cA (c + 1)) t m y = m y) ∧
      (∀ (t : OblivCircuit.Circuit.Tape (p.cB (c + 1))) (m : Mem w),
        OblivCircuit.Circuit.run (p.cB (c + 1)) t m y = m y))
    (hImg : ∀ (mL : Mem w) (V : List (Ent w)) (rr : Regs w 1021) (m : Mem w),
      Rep mL b.lv (b.cDf c + 1) b.bB (b.nEf c) (V ++ arr mL b.bB (b.nEf c)) → (∀ e ∈ V, tagSt (e 1) = 0) →
      arr (svMem (withR a p).sbP rr (wrX m mL p.xa0 p.xout 0 p.nX) 990) (p.xout + R.xB) (R.nEo (c + 1)) =
          arr mL b.bB (b.nEf c) ∧
        ∀ k, (vImg (withR a p) p R (c + 1) (svMem (withR a p).sbP rr (wrX m mL p.xa0 p.xout 0 p.nX) 990)).find? (fk k) =
          (V ++ arr mL b.bB (b.nEf c)).find? (fk k))
    (hD2 : ∀ (vB : OblivCircuit.Circuit.Tape (p.cB (c + 1))) (m : Mem w) (mem3 : ℕ → Mem w),
      arr (OblivCircuit.Circuit.run (p.cB (c + 1)) vB (mrgN (withR a p) p (c + 1) m mem3 (withR a p).L)) R.d2 (R.n2 (c + 1)) =
        arr m R.d2 (R.n2 (c + 1)))
    (HB : HypB (withR a p) p R Pb b c)
    (hMB : M ((c + 1) / b.P0) = (cBld (withR a p) p (c + 1)).M) (hfuB : fu ((c + 1) / b.P0) = fB (p.tj (c + 1)))
    (hcB : ∃ (Cb Cl Ce : ℝ) (Sp : ℕ), OblivHT2.HTCostX (n ((c + 1) / b.P0)) m₁ m₂ (M ((c + 1) / b.P0))
      (fu ((c + 1) / b.P0)) Cb Cl Ce Sp ∧ Sp ≤ (withR a p).cSp (p.tj (c + 1)) ∧ Cb ≤ (p.cCB (p.tj (c + 1)) : ℝ))
    (HD : ∀ v, HypD (withR a p) p R Pb b n c v)
    (hMrg : MrgHyp (withR a p) p Pb b O A n M fu Tl Sim κ mU mν mG (hAR.2 hd).hw fP hlay fE (hAR.2 hd).hLw
      (hAR.2 hd).hcCE c hMe hfue) :
    StepRel (WPW Pb A n M fu Tl Sim κ mU mν mG) O a.NP a.hNP (νAccM a p O fB fE fC)
      (progAccM a p O fB fE fC) A (fun k => b.L.getD k []) (acc b.P0 b.KL WOL.glue b.T)
      (RelA (withR a p) Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O WOL.glue) c := by
  sorry

end OptORAM
