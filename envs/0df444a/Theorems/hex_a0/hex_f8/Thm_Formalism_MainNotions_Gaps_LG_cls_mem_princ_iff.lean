-- Prove2me | Theorems.hex_a0.hex_f8.Thm_Formalism_MainNotions_Gaps_LG_cls_mem_princ_iff
-- name    : Formalism.MainNotions.Gaps.LG.cls_mem_princ_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T07:41:05.947492+00:00
-- url     : https://prove2.me/theorems/a0f83b33-0c8b-5c29-812c-93a041e1f971
-- title:
--   LG: cls mem princ iff
-- statement:
--   The LG construction uses the cls mem princ iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapCls.lean#L56-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapCls.lean#L56-L61

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_b5.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_ClassSet
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_f0.hex_3e.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapCls
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LG
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.UG.P
open scoped TensorProduct
variable {n : Type} [Fintype n] [DecidableEq n]

theorem Formalism.MainNotions.Gaps.LG.cls_mem_princ_iff {A R : Type} [CommRing A] [CommRing R] (ι : R →+* A) (I : Ideal R) (g : GL n A) :
    g ∈ princ (n := n) ι I ↔ ∃ g0 : GL n R, (∀ i j, (g0 : Matrix n n R) i j - (1 : Matrix n n R) i j ∈ I) ∧
      bc ι g0 = g := by sorry
