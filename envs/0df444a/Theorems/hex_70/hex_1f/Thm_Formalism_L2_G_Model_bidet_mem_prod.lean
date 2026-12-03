-- Prove2me | Theorems.hex_70.hex_1f.Thm_Formalism_L2_G_Model_bidet_mem_prod
-- name    : Formalism.L2.G.Model.bidet_mem_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T05:30:00.804305+00:00
-- url     : https://prove2.me/theorems/701f6eaa-ff56-504c-9d86-90f1f3581959
-- title:
--   Model: bidet mem prod
-- statement:
--   The Model construction uses the bidet mem prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/Cartan.lean#L202-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/Cartan.lean#L202-L244

import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_7a.hex_34.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_MulMemRiemannRochSpaceAdd
import Definitions.hex_78.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Cartan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility

theorem Formalism.L2.G.Model.bidet_mem_prod (R : Type) [CommRing R] (r n : ℕ) : ∀ (K : ℕ) (sz : Fin K → ℕ) (hsz : ∀ k, sz k ≤ n)
    (I : ∀ k, Fin (sz k) → Fin r) (ν ν' : Fin n → ℕ), Antitone ν → Antitone ν' → shapeDeg sz = ν + ν' →
    bideterminant R sz hsz I ∈ ProdSpan R r n ν ν' := by sorry
