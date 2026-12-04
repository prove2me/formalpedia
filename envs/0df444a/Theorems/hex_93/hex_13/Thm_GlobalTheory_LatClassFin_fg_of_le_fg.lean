-- Prove2me | Theorems.hex_93.hex_13.Thm_GlobalTheory_LatClassFin_fg_of_le_fg
-- name    : GlobalTheory.LatClassFin.fg_of_le_fg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:29:38.634484+00:00
-- url     : https://prove2.me/theorems/9313d0f2-ab74-5704-b082-930c4486760a
-- title:
--   Lat Class Fin: fg of le fg
-- statement:
--   The Lat Class Fin construction uses the fg of le fg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FiniteClassesLatticesFixedFramePartBoundedScale.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FiniteClassesLatticesFixedFramePartBoundedScale.lean#L19-L25

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_d0.hex_0e.Def_Formalism_HermitianLattices_HermitianLatticesProofs_ClassSetAssembly
import Definitions.hex_d7.hex_aa.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusCovolBound
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_64.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteIsometryClassesDefiniteHermitianBoundedScaStatement
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteLatticesBetweenOfSmulLeStatement
import Definitions.hex_19.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsComplHermitianOrthogonalOfTotallyPositiveStatement
import Definitions.hex_f8.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryExtendOrthogonalByIdentityStatement
import Definitions.hex_7d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLatticeComapSubspaceRingOfIntegersStatement
import Definitions.hex_43.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteClassesLatticesFixedFramePartBoundedScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LatClassFin

theorem GlobalTheory.LatClassFin.fg_of_le_fg {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module (𝓞 K) V]
    {N L : Submodule (𝓞 K) V} (hL : L.FG) (h : N ≤ L) : N.FG := by sorry
