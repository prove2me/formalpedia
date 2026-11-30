-- Prove2me | Theorems.hex_58.hex_50.Thm_Formalism_L2_G_Cmp_cmpL_apply
-- name    : Formalism.L2.G.Cmp.cmpL_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:33:40.531138+00:00
-- url     : https://prove2.me/theorems/5850b614-747c-5d06-8b09-fc786bfdf2ed
-- title:
--   Cmp: cmp L apply
-- statement:
--   The Cmp construction uses the cmp L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/CmpLApply.lean#L88-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/CmpLApply.lean#L88-L89

import Definitions.hex_7b.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ColSpanMap
import Definitions.hex_c9.hex_15.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CmpLApply
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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
open Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Classical
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {Tau : Type} [Fintype Tau] {LL : Type} [Field LL] {p : ℕ}
  (S : StepLevel F E σ J T f bad) (emb : Tau → E →+* ℂ) (embLL : LL →+* ℂ)
  (G : GAtP p) (e : LL →+* G.Kf) (A : LocAt F E n G) (pos : (Σ v : Fin G.P.nV, Fin (G.P.n' v)) ≃ Tau)
  {V cls : Type} [AddCommGroup V] [Module LL V] (embV : V →ₛₗ[embLL] (cls → Frames (gramC J emb) → ℂ))
  (yc : cls → UPts σ J (FiniteAdeleRing (𝓞 F) F))
variable {S emb embLL G e A pos embV yc}

theorem Formalism.L2.G.Cmp.cmpL_apply (hex : ValEx S emb embLL G A pos embV yc) (hu : ValUniq S emb embLL G A pos embV yc) (x : V) :
    cmpL (e := e) hex hu x = cmpC S emb embLL G e A pos embV yc x := by sorry
