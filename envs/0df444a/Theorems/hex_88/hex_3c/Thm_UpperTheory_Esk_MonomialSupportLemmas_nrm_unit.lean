-- Prove2me | Theorems.hex_88.hex_3c.Thm_UpperTheory_Esk_MonomialSupportLemmas_nrm_unit
-- name    : UpperTheory.Esk.MonomialSupportLemmas.nrm_unit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T15:59:43.786492+00:00
-- url     : https://prove2.me/theorems/883c33db-a245-51df-8c98-3c138494abfb
-- title:
--   Monomial Support Lemmas: nrm unit
-- statement:
--   The Monomial Support Lemmas construction uses the nrm unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/RealArchimedeanBounds/AMonoP.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/RealArchimedeanBounds/AMonoP.lean#L14-L16

import Definitions.hex_e9.hex_12.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_ATrans
import Mathlib.NumberTheory.NumberField.ProductFormula
import Definitions.hex_d2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_AMonoP
import Theorems.hex_c8.hex_db.Thm_Formalism_FourierDecayAlt_P_B4_nrm_unit
import Theorems.hex_5b.hex_f1.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_nrm_unit
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.MonomialSupportLemmas
variable {F : Type} [Field F] [NumberField F]

theorem UpperTheory.Esk.MonomialSupportLemmas.nrm_unit {w : Pl F} {x : w.adicCompletion F} (h : Valued.v x = 1) : ‖x‖ = 1 := by sorry
