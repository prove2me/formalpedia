-- Prove2me | Theorems.hex_cf.hex_d7.Thm_Formalism_L2_G_LocGood_eq_one_of_ph
-- name    : Formalism.L2.G.LocGood.eq_one_of_ph
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:02:43.864165+00:00
-- url     : https://prove2.me/theorems/cfd74af8-ae00-5c44-b16d-c34dbe8ab6bd
-- title:
--   Loc Good: eq one of ph
-- statement:
--   The Loc Good construction uses the eq one of ph property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/EqOneOfPh.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/EqOneOfPh.lean#L56-L60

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
include H

theorem Formalism.L2.G.LocGood.eq_one_of_ph (v : Fin G.P.nV) (x : GL (Fin n) (E ⊗[F] (A.pl v).1.adicCompletion F))
    (hx : x ∈ UPts σ J ((A.pl v).1.adicCompletion F)) (h1 : bc (A.ph v) x = 1) : x = 1 := by sorry
