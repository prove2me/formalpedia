-- Prove2me | Theorems.hex_80.hex_5b.Thm_GlobalTheory_Port_loc_lattice_eq_of_torsion_away
-- name    : GlobalTheory.Port.loc_lattice_eq_of_torsion_away
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T22:48:38.454254+00:00
-- url     : https://prove2.me/theorems/805bf894-a9c3-5577-864e-e75672b76a25
-- title:
--   Port: loc lattice eq of torsion away
-- statement:
--   The Port construction uses the loc lattice eq of torsion away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/BaseLatticeSelfDualOfLocalEq.lean#L234-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/BaseLatticeSelfDualOfLocalEq.lean#L234-L262

import Mathlib
import Definitions.hex_c3.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MemberChainFormsLevelPrimeEqMember
import Definitions.hex_2d.hex_9e.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SplitIntPI
import Definitions.hex_65.hex_98.Def_Formalism_LocalToGlobal_HermitianColumns_SymAll
import Definitions.hex_c0.hex_2e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IntSplitOf
import Definitions.hex_7f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BaseLatticeSelfDualOfLocalEq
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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.Port.loc_lattice_eq_of_torsion_away {n : ℕ} (v : HeightOneSpectrum (𝓞 F)) (Λ Λ' : Submodule (𝓞 E) (Fin n → E)) (T : ℕ)
    (hT : (T : 𝓞 F) ∉ v.asIdeal) (h1 : Λ ≤ Λ') (h2 : ∀ y ∈ Λ', (T : E) • y ∈ Λ) : locL v Λ' = locL v Λ := by sorry
