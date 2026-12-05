-- Prove2me | Theorems.hex_77.hex_fb.Thm_WeilConjectures_P1Proper_Assembly_killsH1n_pushforward
-- name    : WeilConjectures.P1Proper.Assembly.killsH1n_pushforward
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:11:10.99536+00:00
-- url     : https://prove2.me/theorems/77fb07ac-8ebe-5629-9814-9e2e6502180a
-- title:
--   Classes of a finite pushforward of a constant sheaf are killed
-- statement:
--   For a local ring $A$ with maximal ideal $\mathfrak m$ and residue field $\kappa$, $p:\mathbb P^1_A\to\operatorname{Spec}A$ is the projection and $i:\mathbb P^1_\kappa\to\mathbb P^1_A$ the closed fibre. For $i:Z\to X$ and $n\in\mathbb N$, `KillsH1n i n G` says: every class $\xi\in H^1(Z,i^*G)$ is killed by $i^*m$ for some monomorphism $m:G\to G'$ with $nG'=0$. `TorsorClassHyp M` says that there are maps $\mathrm{cl}_X$ from finite étale $M$-torsors over $X$ to $H^1(X,M)$, for all schemes $X$, which are surjective, vanish exactly on the torsors with a section, and are compatible with pullback along equivariant cartesian squares (Lean `TorsorClass`). Let $A$ be noetherian henselian local, $\pi:Y\to\mathbb P^1_A$ finite and $K$ a finite abelian group with $nK=0$. Under `TorsorClassHyp K` and `ESurj0A48 A`, `KillsH1n i n` holds for $\pi_*\underline K$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 85.2 (tag 0A5H) and its proof, p. 161. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 85.1 (tag 0A5G), p. 160. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ab.hex_6a.Def_WeilConjectures_P1Proper_AssemblyKill

open WeilConjectures WeilConjectures.P1Proper
open WeilConjectures.P1Proper.Assembly
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.P1Proper.FFaith WeilConjectures.P1Proper.Torsor0A5G
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
variable {X Z : Scheme.{0}} (i : Z ⟶ X) (n : ℕ)
variable {A : Type} [CommRing A] [IsNoetherianRing A] [HenselianLocalRing A]
set_option maxHeartbeats 3200000

theorem WeilConjectures.P1Proper.Assembly.killsH1n_pushforward {Y : Scheme.{0}} (π : Y ⟶ P1 A) [IsFinite π] (K : Ab.{1})
    [Finite K] (hK : n • 𝟙 K = 0) (hT : TorsorClassHyp K) (hE : ESurj0A48 A) :
    KillsH1n (iκ A) n ((smallEtalePushforward π).obj (const Y K)) := by sorry
