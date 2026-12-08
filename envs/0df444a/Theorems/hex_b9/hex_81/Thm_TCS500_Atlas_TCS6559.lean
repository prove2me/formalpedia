-- Prove2me | Theorems.hex_b9.hex_81.Thm_TCS500_Atlas_TCS6559
-- name    : TCS500.Atlas.TCS6559
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:22.066574+00:00
-- url     : https://prove2.me/theorems/b9810aa6-6384-5118-9f01-7f6413ba7f0a
-- title:
--   Generalized star-height problem (TCS-6559)
-- statement:
--   Does there exist a finite nonempty alphabet $\Sigma$ and a regular language $L\subseteq \Sigma^{*}$ such that every generalized regular expression denoting L has Kleene-star nesting depth at least two, when complement is allowed without increasing that depth?
--
--   $\Sigma^{*}$ is the set of all finite words over $\Sigma$, including the empty word $\varepsilon$. A regular language is one accepted by a finite deterministic automaton. Generalized expressions are finite expressions built from $\varnothing , \varepsilon$, and the letters $a\in \Sigma$ using binary union $E\cup F$, concatenation EF, complement $E^{c}$, and Kleene star E*. Their meanings are respectively the empty language, $\{\varepsilon\}, \{a\}$, language union, all concatenations uv with $u\in L(E)$ and $v\in L(F), \Sigma^{*}\setminus L(E)$, and the union of all finite concatenation powers of $L(E)$, including power zero $\{\varepsilon\}$. Set $h(\varnothing )=h(\varepsilon )=h(a)=0, h(E\cup F)=h(\mathrm{EF})=\max \{h(E),h(F)\}, h(E^{c})=h(E)$, and $h(E*)=h(E)+1$. Define $h_{g}(L)=\min \{h(E):L(E)=L\}$, which exists because every regular language has an ordinary regular expression. The question is whether $h_{g}(L)>1$ for at least one such L. There is no bound on expression size, number of complements, union or concatenation depth, automaton size, or alphabet size. Intersection is permitted as the abbreviation $(E^{c}\cup F^{c})^{c}$ and does not add star depth. Backreferences, infinite words, additional predicates and auxiliary alphabets in the final expression are not part of the syntax.
--
--   Prove that some regular language has generalized star height at least two, including a lower bound over all generalized expressions for that language, or prove that every regular language over every finite nonempty alphabet has a generalized expression of star height at most one. Expression size is unrestricted in both alternatives.
-- source:
--   TCS-6559, Generalized star-height problem, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6559. Jean-Éric Pin The star-height problem, Author problem page, last modified 8 August 2013; definitions and distinct generalized versus restricted questions https://www.irif.fr/~jep/Problemes/starheight.html. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Automata.lean (AtlasA.TCS6559).

import Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata

theorem TCS500.Atlas.TCS6559 :
    AtlasA.TCS6559 := by sorry
