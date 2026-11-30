-- Prove2me | Theorems.hex_7b.hex_f6.Thm_GlobalTheory_Mem_TypeNormPin_extend_span
-- name    : GlobalTheory.Mem.TypeNormPin.extend_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:50:36.842696+00:00
-- url     : https://prove2.me/theorems/7bf68583-edac-54f7-a44b-543411d928ed
-- title:
--   Type Norm Pin: extend span
-- statement:
--   The Type Norm Pin construction uses the extend span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermitianCodeWordStagesTypeNormsPrincipal.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermitianCodeWordStagesTypeNormsPrincipal.lean#L39-L40

import Mathlib
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_19.hex_17.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecCond
import Definitions.hex_5d.hex_39.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParPinsOfRec
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_a3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianCodeWordStagesTypeNormsPrincipal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.TypeNormPin
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.L2.Pj
variable {K F : Type} [Field K] [Field F] (φ : K →+* F)

theorem GlobalTheory.Mem.TypeNormPin.extend_span (S : Set K) : extend φ (Submodule.span (𝓞 K) S) = Submodule.span (𝓞 F) (φ '' S) := by sorry
