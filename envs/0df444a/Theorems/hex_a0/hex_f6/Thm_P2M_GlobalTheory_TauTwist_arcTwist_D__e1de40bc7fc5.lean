-- Prove2me | Theorems.hex_a0.hex_f6.Thm_P2M_GlobalTheory_TauTwist_arcTwist_D__e1de40bc7fc5
-- name    : P2M_GlobalTheory_TauTwist_arcTwist_D__e1de40bc7fc5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:28:46.005914+00:00
-- url     : https://prove2.me/theorems/a0f6a6ad-8d92-5c00-b64f-11e6d1cfd78a
-- title:
--   P2 M Global Theory Tau Twist arc Twist D  e1de40bc7fc5: P2 M Global Theory Tau Twist arc Twist D  e1de40bc7fc5
-- statement:
--   The P2 M Global Theory Tau Twist arc Twist D  e1de40bc7fc5 construction uses the P2 M Global Theory Tau Twist arc Twist D  e1de40bc7fc5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsRootOfIsAlgClosed.lean#L181-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsRootOfIsAlgClosed.lean#L181-L181

import Mathlib
import Definitions.hex_34.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteNormalising
import Definitions.hex_f5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PhiRelFamScale
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_ca.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRootOfIsAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TauTwist
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TorusExt
open NumberField
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
variable {l : Level H} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {O' : Type} [CommRing O'] [IsDomain O']
  {b : O →+* O'} (a : ArcIn D l β O' b)
variable {ρ : a.D₀.X → a.D₀.X → O'ˣ}
variable (hρ : letI := H.starRing; IsScalarForm (𝓞 E) ρ)

theorem P2M_GlobalTheory_TauTwist_arcTwist_D__e1de40bc7fc5 : (arcTwist a hρ).D₀ = twist a.D₀ H.w0 (fracPow ρ l.M') := by sorry

alias «GlobalTheory».«TauTwist».«arcTwist_D₀» := P2M_GlobalTheory_TauTwist_arcTwist_D__e1de40bc7fc5
