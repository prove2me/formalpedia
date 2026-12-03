-- Prove2me | Theorems.hex_c7.hex_55.Thm_Formalism_MainNotions_Gaps_LG_cls_princ_map
-- name    : Formalism.MainNotions.Gaps.LG.cls_princ_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T07:41:05.470353+00:00
-- url     : https://prove2.me/theorems/c75569fa-ab80-511d-8743-d142bced3c5f
-- title:
--   LG: cls princ map
-- statement:
--   The LG construction uses the cls princ map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapCls.lean#L63-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapCls.lean#L63-L77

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

theorem Formalism.MainNotions.Gaps.LG.cls_princ_map {A R A' R' : Type} [CommRing A] [CommRing R] [CommRing A'] [CommRing R']
    (ι : R →+* A) (I : Ideal R) (ι' : R' →+* A') (I' : Ideal R') (ψ : A →+* A') (ψ0 : R →+* R')
    (hψ : ∀ x, ι' (ψ0 x) = ψ (ι x)) (hI : I ≤ I'.comap ψ0) (g : GL n A) (hg : g ∈ princ (n := n) ι I) :
    bc ψ g ∈ princ (n := n) ι' I' := by sorry
