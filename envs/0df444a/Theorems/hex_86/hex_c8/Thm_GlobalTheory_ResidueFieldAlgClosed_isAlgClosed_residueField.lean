-- Prove2me | Theorems.hex_86.hex_c8.Thm_GlobalTheory_ResidueFieldAlgClosed_isAlgClosed_residueField
-- name    : GlobalTheory.ResidueFieldAlgClosed.isAlgClosed_residueField
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:02:11.119358+00:00
-- url     : https://prove2.me/theorems/86c8a2ba-74fd-5cde-a1e6-c3f6dd26a6e9
-- title:
--   Residue Field Alg Closed: is Alg Closed residue Field
-- statement:
--   The Residue Field Alg Closed construction uses the is Alg Closed residue Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsAlgClosedResidueField.lean#L9-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsAlgClosedResidueField.lean#L9-L27

import Definitions.hex_51.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingMemCoefficientField
import Definitions.hex_24.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAlgClosedResidueField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ResidueFieldAlgClosed
open Polynomial

theorem GlobalTheory.ResidueFieldAlgClosed.isAlgClosed_residueField {Ω : Type} [Field Ω] [IsAlgClosed Ω] (A : ValuationSubring Ω) :
    IsAlgClosed (IsLocalRing.ResidueField A) := by sorry
