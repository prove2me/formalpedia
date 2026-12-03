-- Prove2me | Theorems.hex_4e.hex_90.Thm_P2M_GlobalTheory_PD_mOm__Multi_D_algebraMap_03e6cc61908c
-- name    : P2M_GlobalTheory_PD_mOm__Multi_D_algebraMap_03e6cc61908c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T05:22:58.139176+00:00
-- url     : https://prove2.me/theorems/4e907ada-5690-5f9a-8234-c2a481646ba4
-- title:
--   P2 M Global Theory PD m Om  Multi D algebra Map 03e6cc61908c: P2 M Global Theory PD m Om  Multi D algebra Map 03e6cc61908c
-- statement:
--   The P2 M Global Theory PD m Om  Multi D algebra Map 03e6cc61908c construction uses the P2 M Global Theory PD m Om  Multi D algebra Map 03e6cc61908c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RiemannFormHermitianLattice.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RiemannFormHermitianLattice.lean#L13-L21

import Mathlib
import Definitions.hex_7d.hex_93.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SurjectiveOfLocallySurjective
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_59.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KahlerFormsOverSubalgebraEqRangeExteriorPower
import Definitions.hex_76.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RiemannFormHermitianLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KaehlerDifferential GlobalTheory.PD GlobalTheory.CechDR GlobalTheory.HodgeCoh
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PD

theorem P2M_GlobalTheory_PD_mOm__Multi_D_algebraMap_03e6cc61908c (k K A : Type) [Field k] [Field K] [Algebra k K] [CommRing A]
    [Algebra k A] [Algebra A K] [IsScalarTower k A K] (q : ℕ) (w : Fin q → A) :
    ((semiHom_algebraMap k A K).mOm q (exteriorPower.ιMulti A q fun j => D k A (w j)) : DR k K) =
      ExteriorAlgebra.ιMulti K q fun j => D k K (algebraMap A K (w j)) := by sorry

alias «GlobalTheory».«PD».«mOm_ιMulti_D_algebraMap» := P2M_GlobalTheory_PD_mOm__Multi_D_algebraMap_03e6cc61908c
