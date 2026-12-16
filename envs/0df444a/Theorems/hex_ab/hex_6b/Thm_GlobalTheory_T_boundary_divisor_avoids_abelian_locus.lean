-- Prove2me | Theorems.hex_ab.hex_6b.Thm_GlobalTheory_T_boundary_divisor_avoids_abelian_locus
-- name    : GlobalTheory.T.boundary_divisor_avoids_abelian_locus
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:34:29.498482+00:00
-- url     : https://prove2.me/theorems/ab6b1b5a-c833-59c5-b8c7-febf260c7bda
-- title:
--   T: boundary divisor avoids abelian locus
-- statement:
--   The T construction uses the boundary divisor avoids abelian locus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BoundaryDivisorAvoidsAbelianLocusStatement.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BoundaryDivisorAvoidsAbelianLocusStatement.lean#L9-L12

import Mathlib
import Definitions.hex_68.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundaryDivisorAvoidsAbelianLocus
import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_e9.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundaryDivisorAvoidsAbelianLocusStatement
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.boundary_divisor_avoids_abelian_locus : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l)
    (c : Coeff l) (Y : Model Xo c (RingHom.id c.F)) (BY : GlobalTheory.EffCartierData Y.X) (n : ℕ),
    (∀ x ∈ BY.idealSheaf.support, x ∉ abLocus Y.t.G) → ∀ z, Y.jQ z ∉ ((BY.idealSheaf ^ n).comap (genι Y)).support := by sorry
