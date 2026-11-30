-- Prove2me | Theorems.hex_b6.hex_0d.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_le_loc_07535a3f497d
-- name    : P2M_Formalism_MainNotions_BridgeLemma__c3eqv_le_loc_07535a3f497d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:59:53.33716+00:00
-- url     : https://prove2.me/theorems/b60d035e-ad29-5240-b486-4d5edfc77407
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  c3eqv le loc 07535a3f497d: P2 M Formalism Main Notions Bridge Lemma  c3eqv le loc 07535a3f497d
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  c3eqv le loc 07535a3f497d construction uses the P2 M Formalism Main Notions Bridge Lemma  c3eqv le loc 07535a3f497d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/FibreCountOfFirstSteps.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/FibreCountOfFirstSteps.lean#L27-L29

import Definitions.hex_4f.hex_6f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FibreCountOfIdentification
import Definitions.hex_31.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LretrCancel
import Definitions.hex_7c.hex_72.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LadjFrame
import Definitions.hex_e0.hex_2a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LFrame
import Definitions.hex_1d.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FibreCountOfFirstSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ}

theorem P2M_Formalism_MainNotions_BridgeLemma__c3eqv_le_loc_07535a3f497d {P : Ideal (𝓞 E)} [hP : P.IsPrime] (L : Submodule (𝓞 E) S.V) : L ≤ Formalism.HermitianLatticesTheory.localization₂ P L := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«c3eqv_le_loc» := P2M_Formalism_MainNotions_BridgeLemma__c3eqv_le_loc_07535a3f497d
