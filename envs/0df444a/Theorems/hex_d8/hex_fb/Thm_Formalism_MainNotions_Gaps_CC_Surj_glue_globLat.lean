-- Prove2me | Theorems.hex_d8.hex_fb.Thm_Formalism_MainNotions_Gaps_CC_Surj_glue_globLat
-- name    : Formalism.MainNotions.Gaps.CC.Surj.glue_globLat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:14:42.617153+00:00
-- url     : https://prove2.me/theorems/d8fbe53d-b75c-57b2-83a9-a3d5facbb945
-- title:
--   Surj: glue glob Lat
-- statement:
--   The Surj construction uses the glue glob Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountSurj.lean#L194-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountSurj.lean#L194-L254

import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_d9.hex_c8.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsAsmHformSmulRight
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_a8.hex_14.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegerDenominator
import Definitions.hex_7e.hex_3b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountSurj
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.Surj
open Formalism.UG Formalism.UG.CS Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)

theorem Formalism.MainNotions.Gaps.CC.Surj.glue_globLat (σ : E →ₐ[F] E) (J : Matrix n n E) {I : Type} [Fintype I] (a : I → 𝔸)
    (ha : CompleteOrthogonalIdempotents a) (γ : I → GL n E) (hγ : ∀ i, γ i ∈ UJ (σ : E →+* E) J)
    (L M : Submodule (𝓞 E) (n → E)) (hMfin : Module.Finite (𝓞 E) M)
    (hMspan : Submodule.span E (M : Set (n → E)) = ⊤)
    (H1 : ∀ i, ∀ x ∈ M, Near (a i) L ((((γ i)⁻¹ : GL n E) : Matrix n n E) *ᵥ x))
    (H2 : ∀ i, ∀ l ∈ L, Near (a i) M ((γ i : Matrix n n E) *ᵥ l)) :
    ∃ g ∈ UPts σ J 𝔸, globLat g L = M := by sorry
