-- Prove2me | Theorems.hex_59.hex_9c.Thm_UpperTheory_V_U3_boxPres_abs
-- name    : UpperTheory.V.U3.boxPres_abs
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:53:02.676215+00:00
-- url     : https://prove2.me/theorems/599cf48a-3c7b-5f7e-8eba-50610c7fd076
-- title:
--   U3: box Pres abs
-- statement:
--   The U3 construction uses the box Pres abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/BoxAbs.lean#L61-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/BoxAbs.lean#L61-L191

import Definitions.hex_79.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BoxDefs
import Definitions.hex_b8.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_GLiftToLiftInHAndSurjective
import Definitions.hex_d7.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoQuot
import Definitions.hex_c7.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_HhGroup
import Definitions.hex_69.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BoxAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.U3
open Matrix IsLocalRing UpperTheory.V.Alg Topology
variable {O : Type} [CommRing O] [IsLocalRing O]

theorem UpperTheory.V.U3.boxPres_abs (hP : LemmaP) (l : ℕ) [Fact l.Prime] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]
    [Finite (ResidueField O)] [CharP (ResidueField O) l] (hl : l ≠ 2) {G Γ H : Type} [Group G] [TopologicalSpace G]
    [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ] [T2Space Γ]
    [Group H] [TopologicalSpace H] (π : G →* Γ) (hq : IsQuotientMap π) (hΦ : PhiCond Γ l) {η : Γ →* ℤˣ}
    {Ψ : Γ →* Oˣ} (hη : IsLocallyConstant η) (hΨ : ∀ j : ℤ, AdicCont (maximalIdeal O) fun g => ((Ψ g ^ j : Oˣ) : O))
    {Kill : Set G} {ι : H →* G} (hι : Continuous ι) {Q : Type} [Fintype Q] (D N : Q → Subgroup G)
    (hND : ∀ q, N q ≤ D q)
    (hK : ∀ (M : Subgroup G) [M.Normal], IsClosed (M : Set G) → ((∀ g ∈ Kill, g ∈ M) ↔ π.ker ≤ M ∧ ∀ q, N q ≤ M))
    (hN : ∀ q, ∀ n ∈ N q, r0 η Ψ (π n) = 1)
    (hloc : ∀ q, (form6 O).IsLocCond ((emb.comp (r0 η Ψ)).comp (π.comp (D q).subtype)) ((N q).subgroupOf (D q))
      (killCond ((emb.comp (rbar O η Ψ)).comp (π.comp (D q).subtype)) ((N q).subgroupOf (D q))))
    (hc : ∀ j, Module.Finite (ResidueField O) ((unitFrame π hq.continuous ι hι D N).Ob (adBar O η Ψ j)) ∧
      Module.finrank (ResidueField O) ((unitFrame π hq.continuous ι hι D N).Ob (adBar O η Ψ j)) =
        Module.finrank (ResidueField O) ((unitFrame π hq.continuous ι hι D N).H1c (adBar O η Ψ j)) + boxDef j)
    (U : Univ (GCond.noCondition O ((η.comp π).comp ι) ((Ψ.comp π).comp ι))) (I : Ideal U.R)
    (B : Univ (BoxCond Kill ι hι U I)) (WB : WPres O ℤ (U.R ⧸ I)) (hW : IsLocPres U I WB) : BoxPres B WB := by sorry
