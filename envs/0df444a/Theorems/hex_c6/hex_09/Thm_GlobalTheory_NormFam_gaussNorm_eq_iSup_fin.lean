-- Prove2me | Theorems.hex_c6.hex_09.Thm_GlobalTheory_NormFam_gaussNorm_eq_iSup_fin
-- name    : GlobalTheory.NormFam.gaussNorm_eq_iSup_fin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:28:21.348538+00:00
-- url     : https://prove2.me/theorems/c609319a-b546-5785-9eb9-c767906a36da
-- title:
--   Norm Fam: gauss Norm eq i Sup fin
-- statement:
--   The Norm Fam construction uses the gauss Norm eq i Sup fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHomogeneousInvariantsNorms.lean#L116-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHomogeneousInvariantsNorms.lean#L116-L130

import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_c8.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHomogeneousInvariantsNorms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LineNorm MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.NormFam
variable {C : Type} [NormedField C]

theorem GlobalTheory.NormFam.gaussNorm_eq_iSup_fin (p : Polynomial C) (n : ℕ) (hn : p.natDegree < n) :
    Polynomial.gaussNorm (NormedField.toAbsoluteValue C) 1 p = ⨆ i : Fin n, ‖p.coeff i‖ := by sorry
