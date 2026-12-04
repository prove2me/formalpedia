-- Prove2me | Theorems.hex_87.hex_ad.Thm_GlobalTheory_GlueUnique_exists_proj
-- name    : GlobalTheory.GlueUnique.exists_proj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T20:28:09.982905+00:00
-- url     : https://prove2.me/theorems/87ad173f-1df5-57d5-aa89-f50d1a0d1b40
-- title:
--   Glue Unique: exists proj
-- statement:
--   The Glue Unique construction uses the exists proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GluedHermitianLatticeUnique.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GluedHermitianLatticeUnique.lean#L16-L22

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_8d.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GluedHermitianLatticeUnique
import Theorems.hex_b3.hex_28.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_exists_proj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Matrix
open Formalism.L2.DIV (Pl)
open Formalism.IndefR.Lev (EAf)
open Formalism.IndefR.Datum (IsSelfDualC)
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents GlobalTheory.AdIsom
open GlobalTheory GlobalTheory.GlueUnique
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.GlueUnique.exists_proj {K M : Type} [Field K] [AddCommGroup M] [Module K M] (U : Submodule K M) :
    ∃ Q : M →ₗ[K] M, (∀ x ∈ U, Q x = 0) ∧ ∀ x, x - Q x ∈ U := by sorry
