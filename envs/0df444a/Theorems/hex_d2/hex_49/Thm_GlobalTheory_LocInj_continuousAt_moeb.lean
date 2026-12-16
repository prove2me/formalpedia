-- Prove2me | Theorems.hex_d2.hex_49.Thm_GlobalTheory_LocInj_continuousAt_moeb
-- name    : GlobalTheory.LocInj.continuousAt_moeb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:39:19.118859+00:00
-- url     : https://prove2.me/theorems/d249d2b5-ed41-5763-b9a9-8f00a731a4b8
-- title:
--   Loc Inj: continuous At moeb
-- statement:
--   The Loc Inj construction uses the continuous At moeb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BoundedDomainArithmeticGroupLocallyInjective.lean#L23-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BoundedDomainArithmeticGroupLocallyInjective.lean#L23-L44

import Mathlib
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_f7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenAndFderivMoebI
import Definitions.hex_d7.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtEqOfPtOfFrameEq
import Definitions.hex_7a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DomainPointStabilizerTrivial
import Definitions.hex_f9.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameDomainCoordinatesHolomorphic
import Definitions.hex_6a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameActionUpperTriangularBlockExistsStatement
import Definitions.hex_a3.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundedDomainArithmeticGroupLocallyInjective
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open Matrix Formalism.DegreeFormula Formalism.MJ Formalism.UG ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.TrueCx Topology Filter
noncomputable section
open GlobalTheory GlobalTheory.LocInj
variable {ι : Type} [Fintype ι] {p q : ℕ}

theorem GlobalTheory.LocInj.continuousAt_moeb (M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) (z : Matrix (Fin p) (Fin q) ℂ)
    (hu : IsUnit (M.toBlocks₂₁ * z + M.toBlocks₂₂).det) :
    ContinuousAt (fun w : Matrix (Fin p) (Fin q) ℂ => moeb M w) z := by sorry
