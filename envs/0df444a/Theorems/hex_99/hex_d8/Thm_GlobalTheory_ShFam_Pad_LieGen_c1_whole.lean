-- Prove2me | Theorems.hex_99.hex_d8.Thm_GlobalTheory_ShFam_Pad_LieGen_c1_whole
-- name    : GlobalTheory.ShFam.Pad.LieGen.c1_whole
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:33:00.080156+00:00
-- url     : https://prove2.me/theorems/99d816a8-23ee-58a1-9c4c-f28b38932b8e
-- title:
--   Lie Gen: c1 whole
-- statement:
--   The Lie Gen construction uses the c1 whole property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RootLetterInjective.lean#L124-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RootLetterInjective.lean#L124-L138

import Mathlib
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_c9.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSlopeBoundsFramesStatement
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootLetterInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Pad.LieGen
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {p : ℕ} [Fact p.Prime] {hp : p.Prime}
  {W : ValuationSubring ℂ} {hW : (p : ℂ) ∈ W.nonunits} (z : AdmAt S κ hp hW) (jc : DV.KW p →+* ℂ)

theorem GlobalTheory.ShFam.Pad.LieGen.c1_whole (l : Fin (D.R.f * N)) (x : Pad.Letter S.Dw) (h : letterOf S.Dw (.inr (l : ℕ)) = some x) :
    ∃ V : (mdlOf z jc).Z.VDiv, (mdlOf z jc).Z.c1 ((mdlOf z jc).lieW.x l) =
      (mdlOf z jc).Z.c1 (z.stepLB false (.inl (x.1, (x.2 : ℕ)))) + (mdlOf z jc).Z.cD V := by sorry
