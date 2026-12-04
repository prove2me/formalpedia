-- Prove2me | Theorems.hex_94.hex_87.Thm_P2M_GlobalTheory_Decompl_let__smul_letE_bcd145590037
-- name    : P2M_GlobalTheory_Decompl_let__smul_letE_bcd145590037
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:42:35.13487+00:00
-- url     : https://prove2.me/theorems/9487f33c-b70f-51ed-bac7-608be1277fca
-- title:
--   P2 M Global Theory Decompl let  smul let E bcd145590037: P2 M Global Theory Decompl let  smul let E bcd145590037
-- statement:
--   The P2 M Global Theory Decompl let  smul let E bcd145590037 construction uses the P2 M Global Theory Decompl let  smul let E bcd145590037 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemPiPowEllOfNearPi.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemPiPowEllOfNearPi.lean#L17-L27

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_fe.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleEmbeddingFrobeniusGaloisCompatStatement
import Definitions.hex_84.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusConstantsPiAdicFiltrationModEll
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemPiPowEllOfNearPi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Decompl
open scoped TensorProduct
open GlobalTheory GlobalTheory.Decompl
variable {O A R : Type} [CommRing O] [CommRing A] [CommRing R] [Algebra O R] {n : ℕ}

theorem P2M_GlobalTheory_Decompl_let__smul_letE_bcd145590037 (φ₀ : PowerSeries O →ₐ[O] PowerSeries O) (o : O) (i : ZMod n) :
    letφ φ₀ (o • letE i : LetA O n) = o • letE (i + 1) := by sorry

alias «GlobalTheory».«Decompl».«letφ_smul_letE» := P2M_GlobalTheory_Decompl_let__smul_letE_bcd145590037
