-- Prove2me | Theorems.hex_be.hex_73.Thm_GlobalTheory_RgGu_Unl_lUnlinkedComm_of_irr
-- name    : GlobalTheory.RgGu.Unl.lUnlinkedComm_of_irr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:04:31.287089+00:00
-- url     : https://prove2.me/theorems/be73b483-5a97-5c6e-9ff1-bb75c8059792
-- title:
--   Unl: l Unlinked Comm of irr
-- statement:
--   The Unl construction uses the l Unlinked Comm of irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/UnlinkedIrreducibility/LUnlinkedIrrOfHeredity.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/UnlinkedIrreducibility/LUnlinkedIrrOfHeredity.lean#L36-L37

import Mathlib
import Definitions.hex_d7.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_UnlinkedIrreducibility_StdIrrQuotGeneric
import Definitions.hex_e7.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_WhittakerRankHeredity_ProdFL
import Definitions.hex_c8.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StdQuotGenericOfStdSubGeneric
import Definitions.hex_d7.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalPairIrreducibleUnlinked
import Definitions.hex_6f.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnlinkedCommuteOfIrreducibleStatement
import Definitions.hex_ab.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRankStandardOfHeredityStatement
import Definitions.hex_e6.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerHeredityStatement
import Definitions.hex_c9.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductReverseContragredientHolds
import Definitions.hex_91.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientSegmentProductEquiv
import Definitions.hex_8b.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnlinkedProductIrreducibleAltBis
import Definitions.hex_9b.hex_7a.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_WhittakerCuspidal_WhitCuspOfSegCuspGeneric
import Definitions.hex_c7.hex_d1.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_UnlinkedIrreducibility_LUnlinkedIrrOfHeredity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RgGu GlobalTheory.RgGu.Unl
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.RgGu.Unl.lUnlinkedComm_of_irr (hL : GlobalTheory.BZSeg.LUnlinkedIrr k) : GlobalTheory.BZSeg.LUnlinkedComm k := by sorry
