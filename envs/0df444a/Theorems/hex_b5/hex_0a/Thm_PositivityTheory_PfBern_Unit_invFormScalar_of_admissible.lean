-- Prove2me | Theorems.hex_b5.hex_0a.Thm_PositivityTheory_PfBern_Unit_invFormScalar_of_admissible
-- name    : PositivityTheory.PfBern.Unit.invFormScalar_of_admissible
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:37:56.555134+00:00
-- url     : https://prove2.me/theorems/b50a3784-b791-5777-b635-afd4af882914
-- title:
--   Unit: inv Form Scalar of admissible
-- statement:
--   The Unit construction uses the inv Form Scalar of admissible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/BernsteinTheoremA/UnitaryKirillovModel/KirillovEndUnitaryOfTheoremA.lean#L198-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/BernsteinTheoremA/UnitaryKirillovModel/KirillovEndUnitaryOfTheoremA.lean#L198-L251

import Mathlib
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_cf.hex_95.Def_GroundTheory_AutomorphicForms_LocallyConstantCompact
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_d5.hex_91.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipApplyCastSuccLast
import Definitions.hex_ed.hex_39.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_UnitaryKirillovModel_KirillovEndUnitaryOfTheoremA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.Automorphic
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.Unit
variable {G : Type} [Group G] [TopologicalSpace G]
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem PositivityTheory.PfBern.Unit.invFormScalar_of_admissible [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (ρ : Representation ℂ G V) (hadm : GroundTheory.Automorphic.IsAdmissible ρ) [ρ.IsIrreducible]
    (B₀ : Sesq V) (hpos : ∀ v, v ≠ 0 → 0 < (B₀ v v).re) (hinv : ∀ g v w, B₀ (ρ g v) (ρ g w) = B₀ v w) :
    InvFormScalar ρ B₀ := by sorry
