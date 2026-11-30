-- Prove2me | Theorems.hex_91.hex_b1.Thm_GlobalTheory_T_exists_etale_away_of_isEtaleAt
-- name    : GlobalTheory.T.exists_etale_away_of_isEtaleAt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:12:00.196219+00:00
-- url     : https://prove2.me/theorems/91b16cf5-1304-5440-a5ad-33814648b54c
-- title:
--   T: exists etale away of is Etale At
-- statement:
--   The T construction uses the exists etale away of is Etale At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleAwayOfIsEtaleAtOffSubmonoidStatement.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleAwayOfIsEtaleAtOffSubmonoidStatement.lean#L14-L18

import Mathlib
import Definitions.hex_08.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleAwayOfIsEtaleAtOffSubmonoid
import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_d5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureFiniteEtale
import Definitions.hex_56.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointAtZero
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodIffEtaleAt
import Definitions.hex_63.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZmodTorsorExistsPointFiniteSeparable
import Definitions.hex_6e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalizationAtPrimeIsDomainIsIntegrallyClos
import Definitions.hex_2b.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleAwayOfIsEtaleAtOffSubmonoidStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_etale_away_of_isEtaleAt : ∀ (R C : Type) [CommRing R] [CommRing C] [Algebra R C] [Algebra.FinitePresentation R C]
    (M : Submonoid R),
    (∀ (Q : Ideal C) [Q.IsPrime], (∀ m ∈ M, algebraMap R C m ∉ Q) → Algebra.IsEtaleAt R Q) →
    ∃ m ∈ M, Algebra.Etale R (Localization.Away (algebraMap R C m)) := by sorry
