-- Prove2me | Theorems.hex_7c.hex_86.Thm_GlobalTheory_InertNbr_IdemOf_resS_eq_zero
-- name    : GlobalTheory.InertNbr.IdemOf.resS_eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:44:14.450553+00:00
-- url     : https://prove2.me/theorems/7c8607bf-c1be-5c83-8bb3-49e35b9e6a0f
-- title:
--   Idem Of: res S eq zero
-- statement:
--   The Idem Of construction uses the res S eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OneSubMemIdS.lean#L45-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OneSubMemIdS.lean#L45-L57

import Mathlib
import Definitions.hex_3d.hex_0d.Def_Formalism_LocalToGlobal_Columns_AdelicLemmas
import Definitions.hex_29.hex_41.Def_Formalism_LocalToGlobal_Columns_TwQCmp
import Definitions.hex_7a.hex_64.Def_Formalism_LocalToGlobal_Columns_HeckeInertLemmas
import Definitions.hex_e8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DivisorsAtInvDualLabelAndStabilizerMul
import Definitions.hex_43.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneSubMemIdS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St resS oToS idS cmpS)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.InertNbr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GlobalTheory.InertNbr.IdemOf
variable {Q : Pl E} {ε : E ⊗[F] Formalism.L2.Herm.Af F} (h : IdemOf F Q ε)
include h

theorem GlobalTheory.InertNbr.IdemOf.resS_eq_zero {w : Pl E} (hw : w ≠ Q) {a : E ⊗[F] Formalism.L2.Herm.Af F} (ha : ε * a ∈ Formalism.L2.Herm.intAf F E) :
    resS F w ⟨ε * a, ha⟩ = 0 := by sorry
