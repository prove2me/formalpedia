-- Prove2me | Theorems.hex_d4.hex_6a.Thm_canonicalStateFromOriginalTripleV3
-- name    : canonicalStateFromOriginalTripleV3
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T18:56:27.769121+00:00
-- url     : https://prove2.me/theorems/d46ad15f-3bc8-5caa-b67b-b1cda710bdde
-- title:
--   canonicalStateFromOriginalTripleV3
-- statement:
--   Automatically extracted helper theorem canonicalStateFromOriginalTripleV3 from oversized parent candidate 89f3c69389a5ba3406362eb368e09b16f580fadcbf39a06ae7b65ac2ab198ec8.
-- source:
--   candidate-decomposition:53637ae3-33ea-5f68-b245-d4e17f9b8749:89f3c69389a5ba3406362eb368e09b16f580fadcbf39a06ae7b65ac2ab198ec8

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.Analysis.SpecificLimits.Basic
import Definitions.hex_45.hex_d0.Def_Kyprianou_Ch06_Bridges_canonicalStateFromTripleV3
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
open Kyprianou.Ch06.Bridges

theorem canonicalStateFromOriginalTripleV3
    {Omega : Type} [MeasurableSpace Omega]
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (w : Omega)
    (h0 : L 0 w = 0) :
    canonicalStateFromTripleV3 (OriginalLocalTimeTriple X L w) =
      (totalLocalTimeV2 L w, terminalExcursionV2 X L w,
        preterminalExcursionConfigurationV2 X L w) := by sorry
