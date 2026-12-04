-- Prove2me | Theorems.hex_71.hex_e6.Thm_Formalism_MainNotions_Gaps_LG_Par_cls_princ_prV
-- name    : Formalism.MainNotions.Gaps.LG.Par.cls_princ_prV
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T07:41:06.262152+00:00
-- url     : https://prove2.me/theorems/71e65754-6753-5e8f-97e3-a5848f7517fc
-- title:
--   Par: cls princ pr V
-- statement:
--   The Par construction uses the cls princ pr V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapCls.lean#L312-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapCls.lean#L312-L319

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {k : ℕ}
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
open Formalism.MainNotions.Gaps.LG.Par
variable (P : Par F E k)

theorem Formalism.MainNotions.Gaps.LG.Par.cls_princ_prV (m : ℕ) (v : HeightOneSpectrum (𝓞 F)) (g : GL (Fin k) 𝒜)
    (hg : g ∈ princ (n := Fin k) (𝒮).subtype (Ideal.span {((m : ℕ) : 𝒮)})) :
    bc (prV (E := E) v) g ∈ princ (n := Fin k) (intV E v).subtype (Ideal.span {((m : ℕ) : intV E v)}) := by sorry
