-- Prove2me | Theorems.hex_6d.hex_db.Thm_GlobalTheory_Mem_Col2_TypeLev_rdLev_of_reads
-- name    : GlobalTheory.Mem.Col2.TypeLev.rdLev_of_reads
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:25:03.004492+00:00
-- url     : https://prove2.me/theorems/6ddbaaa1-87a1-5e97-8509-b24c050d7b11
-- title:
--   Type Lev: rd Lev of reads
-- statement:
--   The Type Lev construction uses the rd Lev of reads property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsPtOfOfDecoRaw.lean#L68-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsPtOfOfDecoRaw.lean#L68-L101

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Definitions.hex_90.hex_de.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SplitStab
import Definitions.hex_43.hex_8d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitIntLoc
import Definitions.hex_4b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdSOfResSEqZero
import Definitions.hex_ce.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPtOfOfDecoRaw
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Col2 Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TypeLev
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable [StarRing E] {hc : CMData F E} [NeZero n] {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}

theorem GlobalTheory.Mem.Col2.TypeLev.rdLev_of_reads {X : Fields} {hc : CMData X.F X.E} {n : ℕ} [NeZero n] {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))} [IsEmpty Q]
    (Λ : LevFam X.E X.K n SG) (Θ : LevQFam X.E X.K n Q) (emb : X.K →+* ℂ) {bad : Set (HeightOneSpectrum (𝓞 X.F))}
    {U : Subgroup (GL (Fin n) (AfE X.F X.E))} {chi : U →* ℂˣ} {y k : GL (Fin n) (AfE X.F X.E)} {p : DecoF X.E n ST SG Q}
    (hp : IsPtOf hc (y * k) p) (hk : ∀ v ∈ bad, bc (prV (E := X.E) v) k = 1) (hT : ∀ P ∈ ST, underPl X.F P ∉ bad)
    (hlev : ∀ x q, IsPtOf hc (y * x * k) q → (x ∈ U ↔ ∃ κ : FrmG Λ Θ, ufGL X.E n κ.1 = 1 ∧ FrmG.incl Λ Θ κ • p = q))
    (hchr : ∀ (x : U) (κ : FrmG Λ Θ), ufGL X.E n κ.1 = 1 → IsPtOf hc (y * x.1 * k) (FrmG.incl Λ Θ κ • p) →
      ((chi x : ℂˣ) : ℂ) = emb ((Λ.chr κ.2.1 * Θ.chr κ.2.2 : X.Kˣ) : X.K)) :
    RdLev hc U chi bad Λ emb := by sorry
