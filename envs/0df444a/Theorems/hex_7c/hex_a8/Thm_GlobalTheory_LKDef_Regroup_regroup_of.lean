-- Prove2me | Theorems.hex_7c.hex_a8.Thm_GlobalTheory_LKDef_Regroup_regroup_of
-- name    : GlobalTheory.LKDef.Regroup.regroup_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:41:35.649311+00:00
-- url     : https://prove2.me/theorems/7ca83a39-51ed-50ba-825c-d8baf9d32aa1
-- title:
--   Regroup: regroup of
-- statement:
--   The Regroup construction uses the regroup of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DformRelEquivalence.lean#L182-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DformRelEquivalence.lean#L182-L256

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_10.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_03.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrbitFibreSwap
import Definitions.hex_76.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DformRelEquivalence
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LKDef GlobalTheory.LKDef.Regroup
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p}
variable (G)
variable {G}
variable (wt : Polynomial G.F → ℂ) (Kf : Subgroup G.GAf) (f : G.GAf → ℂ) (K' : Subgroup (Gr G 1))
  (f' : Gr G 1 → ℂ)

theorem GlobalTheory.LKDef.Regroup.regroup_of
    (hpos : ∀ (B : DForm G) (y : G.Cˣ) (s : ℚ), (y : G.C) * B.β * sh G y = algebraMap ℚ G.C s * B.β → 0 < s)
    (hfin : {q : DCls G | Irreducible (Quot.out q).pol ∧ (Quot.out q).term Kf f 1 K' f' ≠ 0}.Finite)
    (hterm : ∀ (P : DPair G) (hm : (P.γ, P.c) ∈ GlobalTheory.LKCx.grp G P.β),
      P.term Kf f 1 K' f' =
        centSum (GlobalTheory.LKCx.toAfF G P.β P.trivAf.choose P.trivAf.choose_spec.choose P.trivAf.choose_spec.choose_spec)
          (GlobalTheory.LKCx.toP1 G P.β) (MonoidHom.id (Gr G 1)) Kf K' 1 f f' ⟨(P.γ, P.c), hm⟩)
    (hf : ∀ k ∈ Kf, ∀ g, f (k⁻¹ * g * k) = f g) (hf' : ∀ k ∈ K', ∀ g, f' (k⁻¹ * g * sigG G 1 k) = f' g) :
    GlobalTheory.LKDef.dSumIrr G wt Kf f 1 K' f' =
      ∑ᶠ q : GlobalTheory.LKDef.DFCls G, ∑ᶠ c : ConjClasses (GlobalTheory.LKCx.grp G (Quot.out q).β),
        if GlobalTheory.LKDef.RegIrr G (((Quotient.out c : GlobalTheory.LKCx.grp G (Quot.out q).β).1.1 : G.Cˣ) : G.C) then
          wt (minpoly G.F (((Quotient.out c : GlobalTheory.LKCx.grp G (Quot.out q).β).1.1 : G.Cˣ) : G.C)) *
            centSum (GlobalTheory.LKCx.toAfF G (Quot.out q).β (Quot.out q).trivAf.choose (Quot.out q).trivAf.choose_spec.choose
                (Quot.out q).trivAf.choose_spec.choose_spec)
              (GlobalTheory.LKCx.toP1 G (Quot.out q).β) (MonoidHom.id (Gr G 1)) Kf K' 1 f f' (Quotient.out c)
        else 0 := by sorry
