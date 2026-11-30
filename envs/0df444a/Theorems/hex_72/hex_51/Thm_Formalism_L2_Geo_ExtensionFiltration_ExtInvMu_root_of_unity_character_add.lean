-- Prove2me | Theorems.hex_72.hex_51.Thm_Formalism_L2_Geo_ExtensionFiltration_ExtInvMu_root_of_unity_character_add
-- name    : Formalism.L2.Geo.ExtensionFiltration.ExtInvMu.root_of_unity_character_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:10:31.667966+00:00
-- url     : https://prove2.me/theorems/725101af-1297-5a27-b951-b3c57a58dd61
-- title:
--   Ext Inv Mu: root of unity character add
-- statement:
--   The Ext Inv Mu construction uses the root of unity character add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/OperatorNormFibers/PExtInvMuA.lean#L56-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/OperatorNormFibers/PExtInvMuA.lean#L56-L57

import Definitions.hex_f4.hex_12.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_StExtInv
import Definitions.hex_5b.hex_de.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PExtInvMuA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Geo Formalism.L2.Geo.ExtensionFiltration Formalism.L2.Geo.ExtensionFiltration.ExtInvMu
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Geo.ExtensionFiltration.ExtInvSk
variable {K : Type} [Field K] [NumberField K] [StarRing K]
  (K' : Type) [Field K'] [NumberField K'] [StarRing K'] [Algebra K K']

theorem Formalism.L2.Geo.ExtensionFiltration.ExtInvMu.root_of_unity_character_add (A : HLat K) (x y : A.V) : e1 K' A (x + y) = e1 K' A x + e1 K' A y := by sorry
