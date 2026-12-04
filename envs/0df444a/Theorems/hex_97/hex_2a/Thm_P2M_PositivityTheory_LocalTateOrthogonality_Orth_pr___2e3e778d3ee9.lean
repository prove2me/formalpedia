-- Prove2me | Theorems.hex_97.hex_2a.Thm_P2M_PositivityTheory_LocalTateOrthogonality_Orth_pr___2e3e778d3ee9
-- name    : P2M_PositivityTheory_LocalTateOrthogonality_Orth_pr___2e3e778d3ee9
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:51:28.359506+00:00
-- url     : https://prove2.me/theorems/972a8665-441c-5f21-87e9-4c23c8cf55ac
-- title:
--   P2 M Positivity Theory Local Tate Orthogonality Orth pr   2e3e778d3ee9: P2 M Positivity Theory Local Tate Orthogonality Orth pr   2e3e778d3ee9
-- statement:
--   The P2 M Positivity Theory Local Tate Orthogonality Orth pr   2e3e778d3ee9 construction uses the P2 M Positivity Theory Local Tate Orthogonality Orth pr   2e3e778d3ee9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EulerCharacteristicCounts/ExistsCochain.lean#L84-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EulerCharacteristicCounts/ExistsCochain.lean#L84-L90

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_e3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBlochKatoCocycleOfCrysDeRhamPair
import Definitions.hex_c1.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineCoboundaryLift
import Definitions.hex_d9.hex_01.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_ExistsCochain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open PositivityTheory PositivityTheory.LocalTateOrthogonality PositivityTheory.LocalTateOrthogonality.Orth
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    {V' : Type} [AddCommGroup V'] [Module LL V'] [Module Qp V'] [IsScalarTower Qp LL V']
    {ρ : Representation LL G V} {ρ' : Representation LL G V'}
    {P : V →ₗ[LL] V' →ₗ[LL] LL}
open GlobalTheory.FundDel

theorem P2M_PositivityTheory_LocalTateOrthogonality_Orth_pr___2e3e778d3ee9 (x : V ⊗[Qp] B) (v' : V') :
    φVB PD (LL := LL) (V := LL) (pr P B x (v' ⊗ₜ[Qp] 1)) =
      pr P B (φVB PD (LL := LL) (V := V) x) (v' ⊗ₜ[Qp] 1) := by sorry

alias «PositivityTheory».«LocalTateOrthogonality».«Orth».«pr_φ» := P2M_PositivityTheory_LocalTateOrthogonality_Orth_pr___2e3e778d3ee9
