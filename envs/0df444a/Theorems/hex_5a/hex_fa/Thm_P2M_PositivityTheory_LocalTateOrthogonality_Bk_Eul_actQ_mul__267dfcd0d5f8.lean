-- Prove2me | Theorems.hex_5a.hex_fa.Thm_P2M_PositivityTheory_LocalTateOrthogonality_Bk_Eul_actQ_mul__267dfcd0d5f8
-- name    : P2M_PositivityTheory_LocalTateOrthogonality_Bk_Eul_actQ_mul__267dfcd0d5f8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:52:04.959646+00:00
-- url     : https://prove2.me/theorems/5afa6de0-4da2-5bf4-a07d-1b47e554da82
-- title:
--   P2 M Positivity Theory Local Tate Orthogonality Bk Eul act Q mul  267dfcd0d5f8: P2 M Positivity Theory Local Tate Orthogonality Bk Eul act Q mul  267dfcd0d5f8
-- statement:
--   The P2 M Positivity Theory Local Tate Orthogonality Bk Eul act Q mul  267dfcd0d5f8 construction uses the P2 M Positivity Theory Local Tate Orthogonality Bk Eul act Q mul  267dfcd0d5f8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EulerCharacteristicCounts/EquivariantB.lean#L45-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EulerCharacteristicCounts/EquivariantB.lean#L45-L52

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Definitions.hex_41.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardCocyclesMulInvariantsDiscrete
import Definitions.hex_06.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsPerfectCharacterQuotientStatement
import Definitions.hex_7a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasisStatement
import Definitions.hex_ad.hex_20.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_CardH0TwistedDual
import Definitions.hex_07.hex_ca.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_BkPair
import Definitions.hex_01.hex_ba.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_EquivariantB
import Theorems.hex_54.hex_ac.Thm_P2M_GlobalTheory_CompanionTheory_FinCoc_actQ_mul__3bbbc9590b52

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
open PositivityTheory PositivityTheory.LocalTateOrthogonality PositivityTheory.LocalTateOrthogonality.Bk PositivityTheory.LocalTateOrthogonality.Bk.Eul
variable {G : Type} [Group G] {Qp LL O V : Type} [Field Qp] [Field LL] [Algebra Qp LL] [CommRing O]
  [Algebra O LL] [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V] [Module O V]
  [IsScalarTower O LL V] {ρ : Representation LL G V}

theorem P2M_PositivityTheory_LocalTateOrthogonality_Bk_Eul_actQ_mul__267dfcd0d5f8 (L : Lattice (O := O) ρ) (I : Submodule O ↥L.T) (hI : StableSub L I)
    (g h : G) (m : ↥L.T ⧸ I) : actQ L I hI (g * h) m = actQ L I hI g (actQ L I hI h m) := by sorry

alias «PositivityTheory».«LocalTateOrthogonality».«Bk».«Eul».«actQ_mul'» := P2M_PositivityTheory_LocalTateOrthogonality_Bk_Eul_actQ_mul__267dfcd0d5f8
