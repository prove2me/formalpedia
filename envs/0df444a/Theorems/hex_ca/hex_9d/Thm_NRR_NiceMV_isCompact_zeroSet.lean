-- Prove2me | Theorems.hex_ca.hex_9d.Thm_NRR_NiceMV_isCompact_zeroSet
-- name    : NRR.NiceMV.isCompact_zeroSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:54:43.578419+00:00
-- url     : https://prove2.me/theorems/ca9dcaba-151a-5b14-ba61-8a59236723ed
-- title:
--   Nice MV: is Compact zero Set
-- statement:
--   The Nice MV construction uses the is Compact zero Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/ZeroSet.lean#L76-L79
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/ZeroSet.lean#L76-L79

import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice
import Definitions.hex_23.hex_1f.Def_NRR_Multivalued_ZeroSet
set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV

theorem NRR.NiceMV.isCompact_zeroSet
    [CompactSpace X] (φ : NiceMV X) :
    IsCompact φ.zeroSet := by sorry
