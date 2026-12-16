-- Prove2me | Theorems.hex_68.hex_6c.Thm_GlobalTheory_LocInj_moebI_one
-- name    : GlobalTheory.LocInj.moebI_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:35:20.464451+00:00
-- url     : https://prove2.me/theorems/686c66f6-a1b7-5b4f-b4c0-9ce7cebed015
-- title:
--   Loc Inj: moeb I one
-- statement:
--   The Loc Inj construction uses the moeb I one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BoundedDomainArithmeticGroupLocallyInjective.lean#L53-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BoundedDomainArithmeticGroupLocallyInjective.lean#L53-L55

import Mathlib
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_f7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenAndFderivMoebI
import Definitions.hex_d7.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtEqOfPtOfFrameEq
import Definitions.hex_7a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DomainPointStabilizerTrivial
import Definitions.hex_f9.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameDomainCoordinatesHolomorphic
import Definitions.hex_6a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameActionUpperTriangularBlockExistsStatement
import Definitions.hex_a3.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundedDomainArithmeticGroupLocallyInjective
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

theorem GlobalTheory.LocInj.moebI_one (z : ι → Matrix (Fin p) (Fin q) ℂ) : moebI (1 : ι → GL (Fin p ⊕ Fin q) ℂ) z = z := by sorry
