-- Prove2me | Theorems.hex_c1.hex_af.Thm_PositivityTheory_Exh_cuspEmbP_of_refine
-- name    : PositivityTheory.Exh.cuspEmbP_of_refine
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T20:44:03.363175+00:00
-- url     : https://prove2.me/theorems/c1af5572-7eb4-5e9d-92db-5bdbfe416097
-- title:
--   Exh: cusp Emb P of refine
-- statement:
--   The Exh construction uses the cusp Emb P of refine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LanglandsExhaustion/IrreducibleAdmissibleGL.lean#L99-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LanglandsExhaustion/IrreducibleAdmissibleGL.lean#L99-L100

import Definitions.hex_af.hex_c9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_CuspEmbP
import Definitions.hex_8f.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetSubLeftOfAdmissibleStatement
import Definitions.hex_f4.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExhUnipRadOne_e9c494e0d52b1fb0
import Definitions.hex_ac.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_8f.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BernsteinZelevinskyFiniteness
import Definitions.hex_32.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetOfInducedFiltrationStatement
import Definitions.hex_5d.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_InducedCellSemisimplificationStatement
import Definitions.hex_85.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IrreducibleSmoothAdmissibleGLStatement
import Definitions.hex_6d.hex_f3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_IrreducibleAdmissibleGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc
open PositivityTheory PositivityTheory.Exh
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (k)

theorem PositivityTheory.Exh.cuspEmbP_of_refine (hR : RefineP k) : CuspEmbP k := by sorry
