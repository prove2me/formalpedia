-- Prove2me | Theorems.hex_72.hex_82.Thm_TCS500_Atlas_TCS0029_Candidate
-- name    : TCS500.Atlas.TCS0029.Candidate
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-13T02:34:30.467384+00:00
-- url     : https://prove2.me/theorems/72821d05-9f67-5104-ab75-5f52fd76d440
-- title:
--   The exponent for the randomized versus quantum query gap is within $0.01$ of $4$ (TCS500 #430)
-- statement:
--   Let $R(f)$ and $Q(f)$ be the randomized and quantum bit-query complexities with worst-case error at most $1/3$. For nonconstant total Boolean functions, set
--   $$
--   \alpha=\inf\{a\ge0:\exists C>0,\ \forall n\ge1,\ \forall f:\{0,1\}^n\to\{0,1\}\text{ nonconstant},\ R(f)\le C Q(f)^a\}.
--   $$
--   Prove that $|4-\alpha|\le 1/100$. The constant $C$ is independent of $f$ and $n$. The target uses the published TCS500 query model and its absolute-error criterion.
--
--   [Formal answer criterion](https://prove2.me/theorems/6887ec49-1300-5d81-8593-fddb1bd380f4) · [TCS500 problem](https://vaclavrozhon.github.io/atlas/#TCS-0029)
-- source:
--   TCS-0029, https://vaclavrozhon.github.io/atlas/#TCS-0029. https://github.com/openai/math/blob/main/preprints/A-Nearly-Quartic-Separation-Between-Randomized-and-Quantum-Query-Complexity-October-5-2026/quartic-query-separation.pdf

import Definitions.hex_68.hex_87.Def_TCS500_Check_0029

theorem TCS500.Atlas.TCS0029.Candidate : TCS500_Check_0029 (4 : ℝ) := by sorry
