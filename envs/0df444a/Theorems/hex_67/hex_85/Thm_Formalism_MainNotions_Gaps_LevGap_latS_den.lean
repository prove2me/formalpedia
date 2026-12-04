-- Prove2me | Theorems.hex_67.hex_85.Thm_Formalism_MainNotions_Gaps_LevGap_latS_den
-- name    : Formalism.MainNotions.Gaps.LevGap.latS_den
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:01:44.997033+00:00
-- url     : https://prove2.me/theorems/6785c86b-09c5-5ae0-aaa9-608f24504508
-- title:
--   Lev Gap: lat S den
-- statement:
--   The Lev Gap construction uses the lat S den property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapTop.lean#L268-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapTop.lean#L268-L287

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_ed.hex_8e.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabfin
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
variable {F E : Type} [Field F] [Field E] [NumberField E] [Algebra F E]
variable {R : Type} [CommRing R] [Algebra F R] (O : Subring R)
variable [NumberField F]
variable {n : Type} [Fintype n] [DecidableEq n]

theorem Formalism.MainNotions.Gaps.LevGap.latS_den (Λ : Submodule (𝓞 E) (n → E)) (N' : ℕ)
    (h2 : ∀ x ∈ Λ, ∀ i, (N' : E) * x i ∈ intOE E) {y : n → E ⊗[F] R}
    (hy : y ∈ latS (F := F) R (tensInt (F := F) R (intOE E) O) Λ) (i : n) :
    (N' : E ⊗[F] R) * y i ∈ tensInt (F := F) R (intOE E) O := by sorry
