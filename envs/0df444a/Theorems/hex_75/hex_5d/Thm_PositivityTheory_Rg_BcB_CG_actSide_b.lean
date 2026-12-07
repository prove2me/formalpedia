-- Prove2me | Theorems.hex_75.hex_5d.Thm_PositivityTheory_Rg_BcB_CG_actSide_b
-- name    : PositivityTheory.Rg.BcB.CG.actSide_b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:59:33.83408+00:00
-- url     : https://prove2.me/theorems/755d9aba-c2b0-53d5-89a8-e010d60dd552
-- title:
--   CG: act Side b
-- statement:
--   The CG construction uses the act Side b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/ActHcsSlice.lean#L23-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/ActHcsSlice.lean#L23-L61

import Definitions.hex_46.hex_0d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PActPi
import Definitions.hex_a3.hex_20.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PActLoc
import Definitions.hex_b6.hex_b9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PActEq
import Definitions.hex_11.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_ActHcsSlice
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH)
open PositivityTheory.RgBcC.Bridge (along)
open scoped Classical
attribute [local instance] PositivityTheory.Rg.BcB.E.borelH
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
  [MeasurableSpace (G a)] [BorelSpace (G a)] [MeasurableSpace (G b)] [BorelSpace (G b)]
  {Ma : Mods E a} {Mb : Mods E b} {κ : Type} [Fintype κ]

theorem PositivityTheory.Rg.BcB.CG.actSide_b (hMA : MultAlg) (μb : Measure (G b)) [μb.IsHaarMeasure] (f : Io Ma Mb κ → H E a b → ℂ)
    (kb' : Kers Mb) vb' (T' : ℝ) (hkb' : IsMults μb kb' vb' T') (χb : InfinitePlace E → Inf b)
    (hf : ∀ i, Continuous (f i)) (hsm : ∀ i m₁, ∃ φ : Sm E b, φ.1 = fun x => f i (m₁, x))
    (heq : ∀ v (u : Matrix.unitaryGroup (Fin b) ℂ) I x, f I (x * (1, infP b (Pi.mulSingle v (Unitary.toUnits u)))) =
      ∑ l, ent (Mb v) ((Mb v).ρ u⁻¹) (I.1.2 v) l * f ((I.1.1, Function.update I.1.2 v l), I.2) x)
    (heig : ∀ i v g m₁, IsEig (χb v) (along v g fun x => f i (m₁, x)))
    (j₁ : IxA Ma) (i₂ : IxA Mb) (z : κ) (x : H E a b) :
    ∫ yb, ∑ J, (∏ v, ent (Mb v) (kb' v (yb v).val) (i₂ v) (J v)) * f ((j₁, J), z) (x * (1, infP b yb))
      ∂(Measure.pi fun _ => μb) = valA vb' χb * f ((j₁, i₂), z) x := by sorry
