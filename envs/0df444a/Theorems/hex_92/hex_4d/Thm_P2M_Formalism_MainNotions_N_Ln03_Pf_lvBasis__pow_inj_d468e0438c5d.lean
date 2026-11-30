-- Prove2me | Theorems.hex_92.hex_4d.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_lvBasis__pow_inj_d468e0438c5d
-- name    : P2M_Formalism_MainNotions_N_Ln03_Pf_lvBasis__pow_inj_d468e0438c5d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:54:34.966055+00:00
-- url     : https://prove2.me/theorems/924d7dee-dafe-479d-bc7b-1b509d4d3adc
-- title:
--   P2 M Formalism Main Notions N Ln03 Pf lv Basis  pow inj d468e0438c5d: P2 M Formalism Main Notions N Ln03 Pf lv Basis  pow inj d468e0438c5d
-- statement:
--   The P2 M Formalism Main Notions N Ln03 Pf lv Basis  pow inj d468e0438c5d construction uses the P2 M Formalism Main Notions N Ln03 Pf lv Basis  pow inj d468e0438c5d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfLvBasisPhi.lean#L66-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfLvBasisPhi.lean#L66-L69

import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_a2.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvBasisPhi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations TensorProduct
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]

theorem P2M_Formalism_MainNotions_N_Ln03_Pf_lvBasis__pow_inj_d468e0438c5d (k : ℕ) : Function.Injective ((φVB PD (LL := LL) (V := V)) ^ k) := by sorry

alias «Formalism».«MainNotions».«N».«Ln03».«Pf».«lvBasis_φpow_inj» := P2M_Formalism_MainNotions_N_Ln03_Pf_lvBasis__pow_inj_d468e0438c5d
