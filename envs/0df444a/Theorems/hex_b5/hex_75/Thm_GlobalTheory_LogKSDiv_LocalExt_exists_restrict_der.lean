-- Prove2me | Theorems.hex_b5.hex_75.Thm_GlobalTheory_LogKSDiv_LocalExt_exists_restrict_der
-- name    : GlobalTheory.LogKSDiv.LocalExt.exists_restrict_der
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T17:09:40.007691+00:00
-- url     : https://prove2.me/theorems/b575219b-c02a-5f78-b926-98a68fcdd57f
-- title:
--   Local Ext: exists restrict der
-- statement:
--   The Local Ext construction uses the exists restrict der property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsComponentStalkDerivationOfFunctionFieldExt.lean#L17-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsComponentStalkDerivationOfFunctionFieldExt.lean#L17-L46

import Definitions.hex_d9.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapCompStalkAlg
import Definitions.hex_fc.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComponentStalkDerivationOfFunctionFieldExt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_11.hex_a9.Thm_GlobalTheory_Ex_OneGen_ThG_move
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_ZH_TwSec_Fam_move
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.HSApp GlobalTheory.Cartier
open GlobalTheory.AllWt (Psi wtOf cuspOn cuspW secZ ptF LiesOn)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.CompHt (hodgeWt)
open GlobalTheory.LevDesc (TypeFrame grpHR grpGHR levDet secRing move)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.OrbitSep
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogKSDiv GlobalTheory.LogKSDiv.LocalExt

theorem GlobalTheory.LogKSDiv.LocalExt.exists_restrict_der {k A K R : Type} [CommRing k] [CommRing A] [CommRing K] [CommRing R]
    [Algebra k A] [Algebra k K] (φ : A →+* K) (hφ : Function.Injective φ)
    (hk : ∀ c : k, φ (algebraMap k A c) = algebraMap k K c)
    (h : R →+* A) (hfr : ∀ a : A, ∃ r s : R, IsUnit (h s) ∧ a * h s = h r)
    (d : Derivation ℤ R R) (D : Derivation k K K)
    (hD : ∀ r, D (φ (h r)) = φ (h (d r))) :
    ∃ δ : Derivation k A A, (∀ a, D (φ a) = φ (δ a)) ∧ ∀ r, δ (h r) = h (d r) := by sorry
