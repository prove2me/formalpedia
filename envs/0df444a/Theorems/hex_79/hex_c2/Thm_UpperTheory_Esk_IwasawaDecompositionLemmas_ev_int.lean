-- Prove2me | Theorems.hex_79.hex_c2.Thm_UpperTheory_Esk_IwasawaDecompositionLemmas_ev_int
-- name    : UpperTheory.Esk.IwasawaDecompositionLemmas.ev_int
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T15:34:15.942035+00:00
-- url     : https://prove2.me/theorems/79c2ce80-4fe9-55ee-9e0f-f469f02ca6da
-- title:
--   Iwasawa Decomposition Lemmas: ev int
-- statement:
--   The Iwasawa Decomposition Lemmas construction uses the ev int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/RealArchimedeanBounds/IwasawaDecompositionFiniteAdeles.lean#L93-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/RealArchimedeanBounds/IwasawaDecompositionFiniteAdeles.lean#L93-L95

import Definitions.hex_e9.hex_12.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_ATrans
import Definitions.hex_e4.hex_91.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_IwasawaDecompositionFiniteAdeles
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_10.hex_4a.Thm_PI_VolStabSW_VolAAW_ev_int
import Theorems.hex_47.hex_60.Thm_PI_VolStabS_VolAAW_ev_int
import Theorems.hex_ad.hex_2d.Thm_PI_VolStabS_ev_int
import Theorems.hex_ab.hex_fd.Thm_PI_VolStabW_VolAAW_ev_int
import Theorems.hex_93.hex_cc.Thm_PI_VolStabW_ev_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Base UpperTheory.V.Sd UpperTheory.V.Sd.Wc
open scoped Matrix NNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.IwasawaDecompositionLemmas
variable {F : Type} [Field F] [NumberField F]

theorem UpperTheory.Esk.IwasawaDecompositionLemmas.ev_int (x : Af F) : ∀ᶠ w in Filter.cofinite, Valued.v (pLoc F w x) ≤ 1 := by sorry
