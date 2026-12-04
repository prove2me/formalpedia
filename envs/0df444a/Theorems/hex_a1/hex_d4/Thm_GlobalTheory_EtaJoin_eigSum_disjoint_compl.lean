-- Prove2me | Theorems.hex_a1.hex_d4.Thm_GlobalTheory_EtaJoin_eigSum_disjoint_compl
-- name    : GlobalTheory.EtaJoin.eigSum_disjoint_compl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:37:05.187087+00:00
-- url     : https://prove2.me/theorems/a1d45147-7034-540d-a464-a0ee0a95965c
-- title:
--   Eta Join: eig Sum disjoint compl
-- statement:
--   The Eta Join construction uses the eig Sum disjoint compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeckeEigenspaceSumDisjointCompl.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeckeEigenspaceSumDisjointCompl.lean#L9-L13

import Mathlib
import Definitions.hex_31.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RowsExhaust
import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
import Definitions.hex_cf.hex_b0.Def_Formalism_SharpRestriction_LevelLetterCocycles_CongruenceSingleEndomorphism
import Definitions.hex_98.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeEigenspaceSumDisjointCompl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef NumberField IsDedekindDomain GlobalTheory.EtaJoin
open GlobalTheory GlobalTheory.EtaJoin

theorem GlobalTheory.EtaJoin.eigSum_disjoint_compl : ∀ (D : D7) (i : D.nd.Loc) (Y : Set (D.nd.X i)),
    Disjoint (D.nd.eigSum i Y) (D.nd.eigSum i Yᶜ) := by sorry
