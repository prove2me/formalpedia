-- Prove2me | Theorems.hex_6b.hex_21.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_local_ring_is_dvr
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.local_ring_is_dvr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:46:34.013836+00:00
-- url     : https://prove2.me/theorems/6b21e176-5acc-5e20-ac0f-58c1e8896ae9
-- title:
--   Local Lattice Bases: local ring is dvr
-- statement:
--   The Local Lattice Bases construction uses the local ring is dvr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/LocalBasisChangeDecompCompatible.lean#L260-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/LocalBasisChangeDecompCompatible.lean#L260-L274

import Definitions.hex_17.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_WeylLengthDiagonalUnitUniformiser
import Definitions.hex_44.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwDecomp
import Definitions.hex_62.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationDetBasisChange
import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_ec.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LinearIndependentProdRenameOfCard
import Definitions.hex_db.hex_37.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LocalBasisChangeDecompCompatible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open MvPolynomial
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField
open scoped Matrix

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.local_ring_is_dvr (D : D7) (w : D.what₂.places.Pl) : IsDiscreteValuationRing (bwA_Ow D w) := by sorry
