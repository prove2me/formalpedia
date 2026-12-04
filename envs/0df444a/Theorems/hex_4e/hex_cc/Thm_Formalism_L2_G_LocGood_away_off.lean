-- Prove2me | Theorems.hex_4e.hex_cc.Thm_Formalism_L2_G_LocGood_away_off
-- name    : Formalism.L2.G.LocGood.away_off
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:03:06.024322+00:00
-- url     : https://prove2.me/theorems/4ecc6004-f65a-5a0e-830e-870b56597708
-- title:
--   Loc Good: away off
-- statement:
--   The Loc Good construction uses the away off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/EqOneOfPh.lean#L77-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/EqOneOfPh.lean#L77-L81

import Definitions.hex_cd.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
import Definitions.hex_a7.hex_91.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_FramesTr
import Definitions.hex_7f.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CastGLSymmApply
import Definitions.hex_21.hex_3f.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_JPMemAwayP
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_b5.hex_b0.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_EqOneOfPh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.L2.G.Cmp Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {p : ℕ} {G : GAtP p}
open Formalism.L2.G.LocGood
variable {A : LocAt F E n G} (H : LocGood σ J A)

theorem Formalism.L2.G.LocGood.away_off (a : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (w : HeightOneSpectrum (𝓞 F))
    (hw : ((p : ℕ) : 𝓞 F) ∉ w.asIdeal) :
    bc (prV (E := E) w) (((H.sec (ff A a) : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)))⁻¹ * a) =
      bc (prV (E := E) w) a := by sorry
