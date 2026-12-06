-- Prove2me | Theorems.hex_aa.hex_85.Thm_GlobalTheory_Mem_Col2_LvProj_localization_sup_eq_localization_dnN
-- name    : GlobalTheory.Mem.Col2.LvProj.localization_sup_eq_localization_dnN
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:27:55.682557+00:00
-- url     : https://prove2.me/theorems/aa8590b9-6de9-551c-b157-7de80d604e75
-- title:
--   Lv Proj: localization sup eq localization dn N
-- statement:
--   The Lv Proj construction uses the localization sup eq localization dn N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ReductionModPrimeLevelPrimeSmulEq.lean#L130-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ReductionModPrimeLevelPrimeSmulEq.lean#L130-L135

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_68.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvSmulMemOfRedL
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Definitions.hex_76.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReductionModPrimeLevelPrimeSmulEq
import Theorems.hex_97.hex_44.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_localization_sup_eq_localization_dnN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.LvProj
open GlobalTheory.LvT.Pts
open Formalism.HermitianLatticesTheory (localization₂ dual)
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
variable {d : Deco E n ST SG} {a : 𝓞 E}

theorem GlobalTheory.Mem.Col2.LvProj.localization_sup_eq_localization_dnN (hd : d.Ok) (ha : SepElt ST a) (P : ST) (hne : conjPrime₂ P.1 ≠ P.1) {A : Submodule (𝓞 E) (Fin n → E)}
    (hA : A = d.L ⊔ P.1.asIdeal • d.Lsh) : localization₂ P.1.asIdeal A = localization₂ P.1.asIdeal (d.dnN P) := by sorry
