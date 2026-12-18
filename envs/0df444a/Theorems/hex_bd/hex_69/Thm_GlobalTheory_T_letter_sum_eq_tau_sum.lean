-- Prove2me | Theorems.hex_bd.hex_69.Thm_GlobalTheory_T_letter_sum_eq_tau_sum
-- name    : GlobalTheory.T.letter_sum_eq_tau_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T06:28:37.325193+00:00
-- url     : https://prove2.me/theorems/bd69f44d-0e10-5b9e-b998-e14c5be9f237
-- title:
--   T: letter sum eq tau sum
-- statement:
--   The T construction uses the letter sum eq tau sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LetterSumEqTauSumStatement.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LetterSumEqTauSumStatement.lean#L17-L21

import Mathlib
import Definitions.hex_a6.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LetterSumEqTauSum
import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LetterSumEqTauSumStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.letter_sum_eq_tau_sum : ∀ (D : D7) (O : Setup D) (g : (D.host.E →+* ℂ) × ℕ → ℝ),
    ∑ j : Fin (letters O.S.Dw).length, g (((letters O.S.Dw).get j).1, (((letters O.S.Dw).get j).2 : ℕ)) =
      ∑ τ : D.what₂.Tau, ((∑ i ∈ Finset.range O.j, g (DV.tauEmb D τ, i)) +
        ∑ i ∈ Finset.range (O.N - O.j), g (conjEmb (DV.tauEmb D τ), i)) := by sorry
