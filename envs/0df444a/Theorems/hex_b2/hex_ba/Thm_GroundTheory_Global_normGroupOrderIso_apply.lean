-- Prove2me | Theorems.hex_b2.hex_ba.Thm_GroundTheory_Global_normGroupOrderIso_apply
-- name    : GroundTheory.Global.normGroupOrderIso_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:42:08.352529+00:00
-- url     : https://prove2.me/theorems/b2ba65f0-b335-5762-a567-b9d9e639f04f
-- title:
--   Global: norm Group Order Iso apply
-- statement:
--   The Global construction uses the norm Group Order Iso apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ExistenceTheorem/ExistsIsAbelianGaloisRangeIdeleClassNormEqOfFini.lean#L225-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ExistenceTheorem/ExistsIsAbelianGaloisRangeIdeleClassNormEqOfFini.lean#L225-L227

import Mathlib
import Definitions.hex_53.hex_b2.Def_GroundTheory_GlobalFields_ExistenceTheorem_Kummer
import Definitions.hex_ef.hex_fd.Def_GroundTheory_GlobalFields_ExistenceTheorem_NormLimitation
import Definitions.hex_02.hex_1e.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles
import Definitions.hex_43.hex_9c.Def_GroundTheory_GlobalFields_ExistenceTheorem_ExistsIsAbelianGaloisRangeIdeleClassNormEqOfFini
import Theorems.hex_e9.hex_9b.Thm_GroundTheory_LocalField_normGroupOrderIso_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField IdeleGroup
noncomputable section
universe u
variable {K : Type u} [Field K] [NumberField K] {Ω : Type u} [Field Ω] [Algebra K Ω]
variable [IsAlgClosed Ω]

theorem GroundTheory.Global.normGroupOrderIso_apply (L : FiniteAbelianSubfield K Ω) :
    OrderDual.ofDual (normGroupOrderIso K Ω L) = normGroup L := by sorry
