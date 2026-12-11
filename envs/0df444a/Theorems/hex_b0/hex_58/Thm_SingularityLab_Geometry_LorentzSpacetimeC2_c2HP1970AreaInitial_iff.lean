-- Prove2me | Theorems.hex_b0.hex_58.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_c2HP1970AreaInitial_iff
-- name    : SingularityLab.Geometry.LorentzSpacetimeC2.c2HP1970AreaInitial_iff
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T02:30:23.047981+00:00
-- url     : https://prove2.me/theorems/b0583485-81b9-5d19-b079-21424aa15cda
-- title:
--   Dictionary between all-frame cone area and typed Jacobi initial alternatives
-- statement:
--   In dimension four, `C2HP1970AreaInitial` is equivalent to `C2HP1970Initial` for the same actual spacetime. Both retain their actual embedded trapped-surface and compact-hypersurface alternatives. The cone alternative compares the defined all-frame area-reconvergence predicate with its actual Jacobi/expansion predicate. It tests all prescribed null initial directions and all legal physical frames, rather than a selected ray or preferred frame.
--
--   The underlying carrier has the source's smooth atlas, is Hausdorff and second-countable, and is modeled on a finite-dimensional real normed space. The Lorentz metric has the actual C² regularity encoded by `LorentzSpacetimeC2`; these are not arbitrary proposition-valued replacement assumptions.
--
--   This platform item supplies the exact source theorem statement with its actual, separately published definition context. The original source proof is retained in the frozen project; its full platform proof transplant is separate. Open/Proved status on the platform must be read independently of statement confirmation.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2HP1970GeometricInitial.lean, SingularityLab.Geometry.LorentzSpacetimeC2.c2HP1970AreaInitial_iff, lines 33–38. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; verified original source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2HP1970GeometricInitial.lean#L33-L38. The exact source-backed statement and complete accepted proof are published on the platform.
--
--   Published software citation: He Wang, Singularity Theorems Formalization, version 0.1.0. GitHub v0.1.0: https://github.com/iphysresearch/singularity-theorems-formalization/tree/v0.1.0 . Versioned declaration source: https://github.com/iphysresearch/singularity-theorems-formalization/blob/v0.1.0/SingularityLab/Geometry/C2HP1970GeometricInitial.lean#L33-L38 . Zenodo DOI: https://doi.org/10.5281/zenodo.25089525 . ORCID: 0000-0002-1353-391X. License: Apache-2.0 for source code and documentation; CC BY 4.0 only for separately enumerated author-owned PDF appendices (none included in this software release).

import Mathlib
import Definitions.hex_d2.hex_ff.Def_SingularityLab_Geometry_C2HP1970AreaInitial
import Definitions.hex_7c.hex_3c.Def_SingularityLab_C2Context_Geometry_C2HP1970Statement
import Definitions.hex_45.hex_53.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
open Set Filter Topology
open SingularityLab.Geometry
open SingularityLab.Geometry.LorentzSpacetimeC2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {S : LorentzSpacetimeC2 E X}

theorem SingularityLab.Geometry.LorentzSpacetimeC2.c2HP1970AreaInitial_iff (hdim : Module.finrank ℝ E = 4) :
    S.C2HP1970AreaInitial ↔ S.C2HP1970Initial := by sorry
