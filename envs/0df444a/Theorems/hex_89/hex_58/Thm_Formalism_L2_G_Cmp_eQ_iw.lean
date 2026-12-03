-- Prove2me | Theorems.hex_89.hex_58.Thm_Formalism_L2_G_Cmp_eQ_iw
-- name    : Formalism.L2.G.Cmp.eQ_iw
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T05:28:11.91581+00:00
-- url     : https://prove2.me/theorems/8958b069-32db-5548-a21b-cb8eb3a56551
-- title:
--   Cmp: e Q iw
-- statement:
--   The Cmp construction uses the e Q iw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ColSpanMap.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ColSpanMap.lean#L27-L30

import Definitions.hex_cb.hex_33.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CastGLSymmBc
import Definitions.hex_7b.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ColSpanMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {Tau : Type} [Fintype Tau] {LL : Type} [Field LL] {p : ℕ} {G : GAtP p}

theorem Formalism.L2.G.Cmp.eQ_iw (A : LocAt F E n G) (v : Fin G.P.nV) :
    ((A.eQ v : G.P.Qq v →+* (A.pl v).1.adicCompletion F)).comp (A.iw v) = A.phE v := by sorry
