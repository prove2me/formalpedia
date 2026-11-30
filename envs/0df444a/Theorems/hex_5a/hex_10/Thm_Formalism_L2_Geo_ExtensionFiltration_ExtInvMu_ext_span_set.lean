-- Prove2me | Theorems.hex_5a.hex_10.Thm_Formalism_L2_Geo_ExtensionFiltration_ExtInvMu_ext_span_set
-- name    : Formalism.L2.Geo.ExtensionFiltration.ExtInvMu.ext_span_set
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:10:38.860507+00:00
-- url     : https://prove2.me/theorems/5a10739b-a292-59bd-ac51-7a79e6cac20c
-- title:
--   Ext Inv Mu: ext span set
-- statement:
--   The Ext Inv Mu construction uses the ext span set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/OperatorNormFibers/PExtInvMuA.lean#L64-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/OperatorNormFibers/PExtInvMuA.lean#L64-L75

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

theorem Formalism.L2.Geo.ExtensionFiltration.ExtInvMu.ext_span_set (A : HLat K) (S : Set A.V) :
    ext K' A (Submodule.span (𝓞 K) S) = Submodule.span (𝓞 K') (e1 K' A '' S) := by sorry
