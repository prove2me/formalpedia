-- Prove2me | Theorems.hex_d9.hex_ad.Thm_GlobalTheory_ConjExph_exists_isExph_of_cover
-- name    : GlobalTheory.ConjExph.exists_isExph_of_cover
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:58:35.621688+00:00
-- url     : https://prove2.me/theorems/d9ad631f-eda3-5d47-9350-904e1731571c
-- title:
--   Conj Exph: exists is Exph of cover
-- statement:
--   The Conj Exph construction uses the exists is Exph of cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsExphOfCover.lean#L18-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsExphOfCover.lean#L18-L45

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_2a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqConjugateOfIsConjMap
import Definitions.hex_92.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemConjChartSource
import Definitions.hex_ed.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsExphOnEmpty
import Definitions.hex_84.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsExphOn
import Definitions.hex_9d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsExphOnUnion
import Definitions.hex_9a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsExphOfIsExphOnUniv
import Definitions.hex_6c.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsExphOfCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.ChernReg
open scoped TensorProduct ContDiff
set_option autoImplicit false
open GlobalTheory GlobalTheory.ConjExph

theorem GlobalTheory.ConjExph.exists_isExph_of_cover (F : Type) [Field F] [NumberField F] (Y : Var F) (σ : F →+* ℂ)
    (a : ChartForm Y.str σ Y.dim) (ha : IsKaehlerForm (Y.an σ) a) : ∃ E : ChartMap Y.str σ Y.dim, IsExph a E := by sorry
