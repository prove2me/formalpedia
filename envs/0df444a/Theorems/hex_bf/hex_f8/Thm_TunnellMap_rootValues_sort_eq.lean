-- Prove2me | Theorems.hex_bf.hex_f8.Thm_TunnellMap_rootValues_sort_eq
-- name    : TunnellMap.rootValues_sort_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T15:42:22.245875+00:00
-- url     : https://prove2.me/theorems/bff8f488-f373-44e6-89e6-8ac63a15b651
-- title:
--   Tunnell Map: root Values sort eq
-- statement:
--   The Tunnell Map construction uses the root Values sort eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/KernelGenerator.lean#L104-L140
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/KernelGenerator.lean#L104-L140

import Definitions.hex_74.hex_69.Def_TunnellMap_KernelArith
import Definitions.hex_26.hex_ba.Def_TunnellMap_BlockGeneratorCorrect
import Definitions.hex_f8.hex_1a.Def_TunnellMap_LagrangeGauss
import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
set_option autoImplicit true
open TunnellMap
open OrderedGenerator

theorem TunnellMap.rootValues_sort_eq {p : Triple} (F : OrthogonalFrame p) (A q b : ℤ) :
    (rootValues F A q b).sort (· ≤ ·) = rootValuesL F A q b := by sorry
