-- Prove2me | Theorems.hex_61.hex_f2.Thm_P2M_GlobalTheory_TieIdem_coeff_conj_of_central__ce457a23c5d7
-- name    : P2M_GlobalTheory_TieIdem_coeff_conj_of_central__ce457a23c5d7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T11:12:26.191484+00:00
-- url     : https://prove2.me/theorems/61f2d6a5-17b4-5384-896a-4348f3b65617
-- title:
--   P2 M Global Theory Tie Idem coeff conj of central  ce457a23c5d7: P2 M Global Theory Tie Idem coeff conj of central  ce457a23c5d7
-- statement:
--   The P2 M Global Theory Tie Idem coeff conj of central  ce457a23c5d7 construction uses the P2 M Global Theory Tie Idem coeff conj of central  ce457a23c5d7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GroupIdempotentCoefficients.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GroupIdempotentCoefficients.lean#L11-L15

import Mathlib
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_ff.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupIdempotentCoefficients
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop
noncomputable section
open GlobalTheory GlobalTheory.TieIdem

theorem P2M_GlobalTheory_TieIdem_coeff_conj_of_central__ce457a23c5d7 {K : Type} [Field K] {G : Type} [Group G] (e : MonoidAlgebra K G)
    (he : ∀ x, x * e = e * x) (k g : G) : e.coeff (k * g * k⁻¹) = e.coeff g := by sorry

alias «GlobalTheory».«TieIdem».«coeff_conj_of_central'» := P2M_GlobalTheory_TieIdem_coeff_conj_of_central__ce457a23c5d7
