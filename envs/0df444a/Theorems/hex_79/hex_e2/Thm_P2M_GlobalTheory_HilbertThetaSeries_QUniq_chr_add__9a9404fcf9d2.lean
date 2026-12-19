-- Prove2me | Theorems.hex_79.hex_e2.Thm_P2M_GlobalTheory_HilbertThetaSeries_QUniq_chr_add__9a9404fcf9d2
-- name    : P2M_GlobalTheory_HilbertThetaSeries_QUniq_chr_add__9a9404fcf9d2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T14:23:03.590928+00:00
-- url     : https://prove2.me/theorems/79e2b5c2-4823-51d8-b83a-10cc7a902b31
-- title:
--   P2 M Global Theory Hilbert Theta Series QUniq chr add  9a9404fcf9d2: P2 M Global Theory Hilbert Theta Series QUniq chr add  9a9404fcf9d2
-- statement:
--   The P2 M Global Theory Hilbert Theta Series QUniq chr add  9a9404fcf9d2 construction uses the P2 M Global Theory Hilbert Theta Series QUniq chr add  9a9404fcf9d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ConstEqZero.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ConstEqZero.lean#L17-L18

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ConstEqZero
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
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.QUniq

theorem P2M_GlobalTheory_HilbertThetaSeries_QUniq_chr_add__9a9404fcf9d2 {V : Type} [Fintype V] (μ ν x : V → ℝ) : chr (μ + ν) x = chr μ x * chr ν x := by sorry

alias «GlobalTheory».«HilbertThetaSeries».«QUniq».«chr_add'» := P2M_GlobalTheory_HilbertThetaSeries_QUniq_chr_add__9a9404fcf9d2
