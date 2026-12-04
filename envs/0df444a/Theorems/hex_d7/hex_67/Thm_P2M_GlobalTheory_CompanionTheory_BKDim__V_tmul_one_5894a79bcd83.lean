-- Prove2me | Theorems.hex_d7.hex_67.Thm_P2M_GlobalTheory_CompanionTheory_BKDim__V_tmul_one_5894a79bcd83
-- name    : P2M_GlobalTheory_CompanionTheory_BKDim__V_tmul_one_5894a79bcd83
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:49.85993+00:00
-- url     : https://prove2.me/theorems/d767ce41-d7b8-5278-93e6-edc919ad18ae
-- title:
--   P2 M Global Theory Companion Theory BKDim  V tmul one 5894a79bcd83: P2 M Global Theory Companion Theory BKDim  V tmul one 5894a79bcd83
-- statement:
--   The P2 M Global Theory Companion Theory BKDim  V tmul one 5894a79bcd83 construction uses the P2 M Global Theory Companion Theory BKDim  V tmul one 5894a79bcd83 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/TmulOneMemDcris.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/TmulOneMemDcris.lean#L31-L33

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_6b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoRightExact
import Definitions.hex_c8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsComponentEquiv
import Definitions.hex_b3.hex_92.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_LinearRelationExactSequenceDimStatement
import Definitions.hex_f8.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_TmulOneMemDcris
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BKDim
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)

theorem P2M_GlobalTheory_CompanionTheory_BKDim__V_tmul_one_5894a79bcd83 (v : V) :
    ιV PD (LL := LL) (V := V) (v ⊗ₜ[Qp] (1 : B)) = v ⊗ₜ[Qp] (1 : BdR) := by sorry

alias «GlobalTheory».«CompanionTheory».«BKDim».«ιV_tmul_one» := P2M_GlobalTheory_CompanionTheory_BKDim__V_tmul_one_5894a79bcd83
