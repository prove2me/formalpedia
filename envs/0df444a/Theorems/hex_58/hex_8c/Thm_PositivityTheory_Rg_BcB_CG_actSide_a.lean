-- Prove2me | Theorems.hex_58.hex_8c.Thm_PositivityTheory_Rg_BcB_CG_actSide_a
-- name    : PositivityTheory.Rg.BcB.CG.actSide_a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:00:10.182788+00:00
-- url     : https://prove2.me/theorems/588c7c62-6bae-5b9d-95b4-a91618bc8252
-- title:
--   CG: act Side a
-- statement:
--   The CG construction uses the act Side a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/ActHcsSlice.lean#L70-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/ActHcsSlice.lean#L70-L108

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
  [MeasurableSpace (G a)] [BorelSpace (G a)]
  {Ma : Mods E a} {Mb : Mods E b} {κ : Type}

theorem PositivityTheory.Rg.BcB.CG.actSide_a (hMA : MultAlg) (μa : Measure (G a)) [μa.IsHaarMeasure] (f : Io Ma Mb κ → H E a b → ℂ)
    (ka' : Kers Ma) va' (T' : ℝ) (hka' : IsMults μa ka' va' T') (χa : InfinitePlace E → Inf a)
    (hf : ∀ i, Continuous (f i)) (hsm : ∀ i m₂, ∃ φ : Sm E a, φ.1 = fun x => f i (x, m₂))
    (heq : ∀ v (u : Matrix.unitaryGroup (Fin a) ℂ) I x, f I (x * (infP a (Pi.mulSingle v (Unitary.toUnits u)), 1)) =
      ∑ l, ent (Ma v) ((Ma v).ρ u⁻¹) (I.1.1 v) l * f ((Function.update I.1.1 v l, I.1.2), I.2) x)
    (heig : ∀ i v g m₂, IsEig (χa v) (along v g fun x => f i (x, m₂)))
    (i₁ : IxA Ma) (i₂ : IxA Mb) (z : κ) (x : H E a b) :
    ∫ ya, ∑ J, (∏ v, ent (Ma v) (ka' v (ya v).val) (i₁ v) (J v)) * f ((J, i₂), z) (x * (infP a ya, 1))
      ∂(Measure.pi fun _ => μa) = valA va' χa * f ((i₁, i₂), z) x := by sorry
