-- Prove2me | Theorems.hex_cd.hex_b3.Thm_GlobalTheory_Mem_Col2_BwLat_mem_localization_latticeOf
-- name    : GlobalTheory.Mem.Col2.BwLat.mem_localization_latticeOf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T07:07:39.585549+00:00
-- url     : https://prove2.me/theorems/cdb38eba-59d8-512f-b15d-f06a670d93a0
-- title:
--   Bw Lat: mem localization lattice Of
-- statement:
--   The Bw Lat construction uses the mem localization lattice Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsBasisAtOfIsLocBasis.lean#L137-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsBasisAtOfIsLocBasis.lean#L137-L153

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemClosureIff
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBasisAtOfIsLocBasis
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.BwLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.LvT.Built.ValLat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι]
variable {ST SG : Finset (HeightOneSpectrum (𝓞 E))}

theorem GlobalTheory.Mem.Col2.BwLat.mem_localization_latticeOf [StarRing K] (S : GStep E K n) [Finite S.Cl] (emb : ι → E →+* K) (lam : ι → DomWeight n)
    (h : (S.fam emb lam).Ok) (M : S.Cl → Submodule (𝓞 K) (Formalism.L2.DIV.VV K lam)) (w : HeightOneSpectrum (𝓞 K))
    (x : S.FormsK emb lam h) :
    (∃ s : 𝓞 K, s ∉ w.asIdeal ∧ s • x ∈ S.latOf emb lam h M) ↔ ∀ c, x.1 c ∈ localization₂ w.asIdeal (M c) := by sorry
