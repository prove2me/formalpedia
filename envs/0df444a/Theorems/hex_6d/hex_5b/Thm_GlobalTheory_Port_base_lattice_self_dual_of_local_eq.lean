-- Prove2me | Theorems.hex_6d.hex_5b.Thm_GlobalTheory_Port_base_lattice_self_dual_of_local_eq
-- name    : GlobalTheory.Port.base_lattice_self_dual_of_local_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T22:48:43.975678+00:00
-- url     : https://prove2.me/theorems/6d5bda2e-fdd4-58f3-8509-0699f7283a12
-- title:
--   Port: base lattice self dual of local eq
-- statement:
--   The Port construction uses the base lattice self dual of local eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/BaseLatticeSelfDualOfLocalEq.lean#L293-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/BaseLatticeSelfDualOfLocalEq.lean#L293-L300

import Mathlib
import Definitions.hex_c3.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MemberChainFormsLevelPrimeEqMember
import Definitions.hex_2d.hex_9e.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SplitIntPI
import Definitions.hex_65.hex_98.Def_Formalism_LocalToGlobal_HermitianColumns_SymAll
import Definitions.hex_c0.hex_2e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IntSplitOf
import Definitions.hex_7f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BaseLatticeSelfDualOfLocalEq
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Port
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ChartsLv
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.AgreeLv Formalism.L2.Herm
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {i : ℕ} {hi : i + 1 ≤ D.R.m}

theorem GlobalTheory.Port.base_lattice_self_dual_of_local_eq (Fo : FormsIn M (i + 1) hi) (p : ℕ) (Lh : Fo.Ch → Submodule (𝓞 D.host.E) (Fin (D.sp.X (i + 1)).rank → D.host.E))
    (hcar : ∀ β, (Fo.K β).lev.Lb = reL (rankN D (i + 1) hi) (Lh β))
    (hL : ∀ β (w' : HeightOneSpectrum (𝓞 D.host.F)), ((p : ℕ) : 𝓞 D.host.F) ∈ w'.asIdeal →
      locL w' (Lh β) = locL w' (crdLat (D.sp.X (i + 1)) (D.sp.X (i + 1)).L0)) : BaseLatticeSelfDualAbove Fo p := by sorry
