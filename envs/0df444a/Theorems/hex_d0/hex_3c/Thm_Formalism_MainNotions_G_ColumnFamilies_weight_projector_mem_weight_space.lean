-- Prove2me | Theorems.hex_d0.hex_3c.Thm_Formalism_MainNotions_G_ColumnFamilies_weight_projector_mem_weight_space
-- name    : Formalism.MainNotions.G.ColumnFamilies.weight_projector_mem_weight_space
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:36:41.611484+00:00
-- url     : https://prove2.me/theorems/d03c99df-675c-5a0f-a30c-f7a78def4fcf
-- title:
--   Column Families: weight projector mem weight space
-- statement:
--   The Column Families construction uses the weight projector mem weight space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/ToralGalois.lean#L11-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/ToralGalois.lean#L11-L27

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_ed.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ToralGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.ColumnFamilies.weight_projector_mem_weight_space {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (E : GLOps n K V)
    (htop : (⨆ mu : Fin n → ℤ, weightSp E mu) = ⊤) (mu : Fin n → ℤ) (e : Module.End K V) (he : IsWtProj E mu e)
    (x : V) : e x ∈ weightSp E mu := by sorry
