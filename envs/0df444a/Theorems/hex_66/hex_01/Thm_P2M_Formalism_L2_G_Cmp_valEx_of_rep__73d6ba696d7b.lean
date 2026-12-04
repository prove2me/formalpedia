-- Prove2me | Theorems.hex_66.hex_01.Thm_P2M_Formalism_L2_G_Cmp_valEx_of_rep__73d6ba696d7b
-- name    : P2M_Formalism_L2_G_Cmp_valEx_of_rep__73d6ba696d7b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:57:59.132623+00:00
-- url     : https://prove2.me/theorems/6601ae7d-c58f-5ca8-ae42-23d3e7d28254
-- title:
--   P2 M Formalism L2 G Cmp val Ex of rep  73d6ba696d7b: P2 M Formalism L2 G Cmp val Ex of rep  73d6ba696d7b
-- statement:
--   The P2 M Formalism L2 G Cmp val Ex of rep  73d6ba696d7b construction uses the P2 M Formalism L2 G Cmp val Ex of rep  73d6ba696d7b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/NatActRVtupR.lean#L168-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/NatActRVtupR.lean#L168-L172

import Definitions.hex_f7.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ValUniqOf
import Definitions.hex_08.hex_ef.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_RationalPointsLeHolds
import Definitions.hex_cb.hex_33.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CastGLSymmBc
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_cd.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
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
open Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {Tau : Type} [Fintype Tau] {LL : Type} [Field LL] {p : ℕ}
variable (S : StepLevel F E σ J T f bad) (emb : Tau → E →+* ℂ) (embLL : LL →+* ℂ)
  (G : GAtP p) (A : LocAt F E n G) (pos : (Σ v : Fin G.P.nV, Fin (G.P.n' v)) ≃ Tau)
  {V cls : Type} [AddCommGroup V] [Module LL V] (embV : V →ₛₗ[embLL] (cls → Frames (gramC J emb) → ℂ))
  (yc : cls → UPts σ J (FiniteAdeleRing (𝓞 F) F))
variable {S emb embLL G A pos embV yc}

theorem P2M_Formalism_L2_G_Cmp_valEx_of_rep__73d6ba696d7b (tE : Tau → E →+* LL) (htE : ∀ τ x, embLL (tE τ x) = emb τ x)
    (hc : ∀ τ x, emb τ (σ x) = starRingEnd ℂ (emb τ x)) (hBs : cT (σ : E →+* E) A.B.1 * J * A.B.1 = 1) (hA : AdExt S emb embLL embV yc) (hP : PtEx S G A yc)
    (hO : PtOne S G A) (h1 : EvRatRep emb embLL G A pos embV) (h2 : ChiRatAll S embLL) :
    ValEx S emb embLL G A pos embV yc := by sorry

alias «Formalism».«L2».«G».«Cmp».«valEx_of_rep'» := P2M_Formalism_L2_G_Cmp_valEx_of_rep__73d6ba696d7b
