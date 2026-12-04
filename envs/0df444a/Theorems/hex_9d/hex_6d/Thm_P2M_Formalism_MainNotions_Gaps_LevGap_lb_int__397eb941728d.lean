-- Prove2me | Theorems.hex_9d.hex_6d.Thm_P2M_Formalism_MainNotions_Gaps_LevGap_lb_int__397eb941728d
-- name    : P2M_Formalism_MainNotions_Gaps_LevGap_lb_int__397eb941728d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:01:13.532244+00:00
-- url     : https://prove2.me/theorems/9d6d28ff-fdaa-524a-905e-468fa2d07a8f
-- title:
--   P2 M Formalism Main Notions Gaps Lev Gap lb int  397eb941728d: P2 M Formalism Main Notions Gaps Lev Gap lb int  397eb941728d
-- statement:
--   The P2 M Formalism Main Notions Gaps Lev Gap lb int  397eb941728d construction uses the P2 M Formalism Main Notions Gaps Lev Gap lb int  397eb941728d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapTop.lean#L705-L707
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapTop.lean#L705-L707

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
open Formalism.MainNotions.Gaps.LG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
variable {k : ℕ} (P : Par F E k) (v : HeightOneSpectrum (𝓞 F))

theorem P2M_Formalism_MainNotions_Gaps_LevGap_lb_int__397eb941728d : ∀ x ∈ P.Lb, ∀ i, ((1 : ℕ) : E) * x i ∈ intOE E := by sorry

alias «Formalism».«MainNotions».«Gaps».«LevGap».«lb_int'» := P2M_Formalism_MainNotions_Gaps_LevGap_lb_int__397eb941728d
