-- Prove2me | Theorems.hex_b9.hex_34.Thm_P2M_Formalism_L2_DIV_actP_smul__c5afa476f548
-- name    : P2M_Formalism_L2_DIV_actP_smul__c5afa476f548
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:57:25.976078+00:00
-- url     : https://prove2.me/theorems/b93446a9-78db-5142-bb71-4ec3de3404c0
-- title:
--   P2 M Formalism L2 DIV act P smul  c5afa476f548: P2 M Formalism L2 DIV act P smul  c5afa476f548
-- statement:
--   The P2 M Formalism L2 DIV act P smul  c5afa476f548 construction uses the P2 M Formalism L2 DIV act P smul  c5afa476f548 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/NablaIndependenceHolds.lean#L519-L520
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/NablaIndependenceHolds.lean#L519-L520

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_21.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanLocalIff
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix Pointwise
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
local notation "Ow" => Formalism.L2.Col.Ow

theorem P2M_Formalism_L2_DIV_actP_smul__c5afa476f548 (lam : ι → DomWeight n) (g : ι → GL (Fin n) K) (r : 𝓞 K) (F : Pol K ι n) :
    actP lam g (r • F) = r • actP lam g F := by sorry

alias «Formalism».«L2».«DIV».«actP_smul₂» := P2M_Formalism_L2_DIV_actP_smul__c5afa476f548
